import A5Seven079
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c17283 (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c17251 h t _x14 h2 _x15 _x6 h1 _x1)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 1 5 := fun t => c409 h h7 h5 t h8 h6 h4
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p false 0 2 := fun t => c17264 h t _x17 _x14 _x15 _x6 _x8 _x1
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c17271 h t _x17 _x14 _x15 _x6 _x8 _x1)
  have h15 : ¬ p true 1 6 := fun t => c17278 h t _x17 _x14 _x15 _x6 _x8 _x1
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c17281 h t _x17 _x14 _x15 _x6 _x8 _x1
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c693 h h7 h18 t h8 h6 h4
  have h20 : ¬ p false 2 4 := fun t => c17282 h t h18 h15 h14 h13 _x17 h3 h8 h4 h6 _x8 _x1
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c927 h _x1 h17 h1 _x6 t h20 _x14 _x15)
  have h23 : ¬ p false 3 4 := fun t => c742 h h16 h0 h22 t h3 h14
  have h24 : ¬ p false 3 6 := fun t => c13137 h h22 h16 h0 _x1 h14 _x17 h3 h17 h10 t
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  have h27 : ¬ p true 5 6 := fun t => c683 h h11 h18 h25 h21 h8 t
  have h28 : ¬ p true 1 3 := fun t => c161 h h13 h5 t h25 h4 h6
  have h29 : ¬ p true 4 5 := fun t => c687 h h11 h18 h25 t h8 h6
  have h30 : ¬ p true 1 2 := fun t => c153 h h18 h5 t h6 h4 h25
  have h31 : ¬ p true 0 5 := fun t => c689 h t h18 h25 h4 h6 h8
  have h32 : ¬ p true 1 4 := fun t => c169 h h18 h5 t h21 h6 h26
  exact c1338 h h30 h28 h32 h15 h31 h19 h29 h27
theorem c17284 (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 3 5 := fun t => c17283 h t _x14 _x15 _x6 _x8 _x1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p true 1 5 := fun t => c409 h h9 h8 t h5 h2 h7
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p true 0 3 := fun t => c693 h h9 t h4 h5 h2 h7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c17251 h t _x14 h6 _x15 _x6 h14 _x1)
  have h16 : ¬ p true 3 4 := fun t => c719 h h1 h9 t h4 h5 h2
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c80 h h13 t h0 h11 h15 h17
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c17225 h t h4 h5 h19 h2 h1 _x1
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c17270 h h13 t _x21 h18 h15 _x14 h6 h2 _x6 _x1)
  have h24 : ¬ p true 2 3 := fun t => c17224 h t h22 h4 h5 h19 h2 h1 _x1
  have h25 : ¬ p false 0 5 := fun t => c106 h t h13 _x8 h0 h23 h15
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c1124 h _x1 h18 h14 h25 t _x15 h6 _x21)
  exact c858 h h27 h11 h15 h23 h26 h21
theorem c17285 (_x32 : p true 1 6) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 5 6 := fun t => c427 h h0 h1 _x32 t _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c423 h t h1 _x32 _x41 _x34 _x35
  exact c1699 h _x24 _x29 _x37 _x39 h3 _x31 _x40 h2
theorem c17286 (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 1 5 := fun t => c409 h h6 h7 t h8 h3 h2
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c17251 h t _x14 h1 _x15 _x6 h5 _x1)
  have h12 : ¬ p false 3 5 := fun t => c17283 h t _x14 _x15 _x6 _x8 _x1
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c6727 h h12 _x6 t
  have h15 : ¬ p true 0 3 := fun t => c693 h h6 t h13 h8 h3 h2
  have h16 : ¬ p true 3 4 := fun t => c719 h h4 h6 t h13 h8 h3
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : ¬ p false 0 2 := fun t => c80 h h17 t h0 h10 h11 h18
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 3 6 := fun t => c17225 h t h13 h8 h20 h3 h4 _x1
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c17284 h t _x14 _x15 _x6 _x8 _x1)
  have h24 : ¬ p true 4 5 := fun t => c17227 h t h23 h13 h8 h11 h3 h4 _x1
  have h25 : ¬ p false 2 4 := fun t => c760 h _x8 h0 t h11 h23 h22
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h25 t)
  have h27 : ¬ p true 1 6 := fun t => c17285 h t h26 h24 h21 h16 h15 h14 h9 h8 h2 _x1
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h27)
  have h29 : ¬ p false 2 3 := fun t => c742 h h28 h0 t h18 h11 h23
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c12 h h29 t)
  have h31 : p false 0 5 := Classical.byContradiction (fun t => c917 h _x1 h5 t _x6 h29 h25 _x14 _x15)
  exact c17280 h h16 h14 h31 h30 h26 h17 h28 h23 h9 h8 h2 h3 h4 h7
theorem c17287 (_x35 : p true 2 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 1 5 := fun t => c409 h h3 h4 t _x35 h1 _x41
  have h6 : ¬ p true 1 6 := fun t => c421 h h3 h4 t h1 _x35 h0
  have h7 : ¬ p true 1 4 := fun t => c399 h h2 h4 t h0 _x35 h1
  have h8 : ¬ p true 1 2 := fun t => c387 h h2 h4 t _x35 h0 _x41
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h11 : ¬ p false 3 5 := fun t => c17248 h _x2 t h8 h7 h6 _x19 h5 _x35 _x41 _x15 _x6 _x4 h3
  have h12 : ¬ p true 0 3 := fun t => c17247 h t h8 h7 h6 h0 h5 _x35 _x41 h1 h2 h3
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : ¬ p true 3 4 := fun t => c719 h h2 h3 t h13 _x35 h1
  have h16 : ¬ p false 3 4 := fun t => c100 h h14 _x2 _x14 h9 h10 t
  exact c16 h h16 h15
theorem c17288 (_x39 : p true 3 6) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 5 := fun t => c581 h h0 _x24 _x39 _x32 t _x40
  have h3 : ¬ p true 1 4 := fun t => c521 h _x24 h1 t _x40 _x42 _x39
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  exact c92 h _x3 _x2 _x13 h5 h4 _x17
theorem c17289 (_x23 : p true 0 2) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 5 := fun t => c413 h _x23 _x22 t _x40 _x41 _x36
  have h1 : ¬ p true 1 4 := fun t => c401 h _x23 _x22 t _x40 _x42 _x36
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c92 h _x3 _x2 _x13 h3 h2 _x17
theorem c17290 (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 5 := fun t => c545 h _x24 h1 _x32 _x41 _x40 t
  have h3 : ¬ p true 1 3 := fun t => c561 h h0 _x24 t _x32 _x42 _x40
  have h4 : ¬ p true 3 6 := fun t => c17288 h t _x24 _x13 _x3 _x32 _x42 _x17 _x2 _x40 _x1
  exact c1457 h _x23 _x28 _x34 _x35 h3 _x37 h2 h4
theorem c17291 (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 3 := fun t => c513 h h0 h1 t _x39 _x42 _x40
  have h3 : ¬ p true 3 5 := fun t => c541 h h0 h1 _x32 _x39 t _x40
  exact c1461 h _x23 _x28 _x34 _x35 _x24 h2 _x37 h3
theorem c17292 (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : ¬ p true 0 3 := fun t => c17290 h t _x37 _x34 _x23 _x13 _x3 _x32 _x28 _x42 _x17 _x35 _x2 _x40 _x41 _x1
  have h2 : ¬ p true 3 6 := fun t => c17291 h t h1 _x37 _x34 _x23 _x32 _x28 _x42 _x35 _x40 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c1460 h _x23 _x28 _x34 _x35 h1 t _x37 h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1458 h _x23 _x28 _x34 _x35 h1 _x37 t h2)
  exact c605 h _x27 h0 _x40 h4 h3 _x32
theorem c17293 (_x34 : ¬ p true 2 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 0 2 := fun t => c17289 h t _x13 _x3 h5 _x17 _x2 h4 h3 h1 h0
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : ¬ p true 1 2 := fun t => c393 h h7 h0 t h1 h5 h4
  have h9 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h11 : ¬ p true 2 5 := fun t => c17287 h t _x2 _x19 h10 h3 _x15 _x6 h9 _x1
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c17292 h t _x34 h6 _x13 _x3 _x32 h8 h5 _x17 h11 _x2 h4 h3 h12 _x1)
  have h14 : ¬ p true 0 3 := fun t => c549 h t h0 _x32 h5 h4 h13
  have h15 : ¬ p true 3 5 := fun t => c547 h h7 h0 _x32 h5 t h13
  have h16 : ¬ p true 1 3 := fun t => c503 h h12 h0 t h13 h4 h5
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c1459 h h6 h8 _x34 h11 h14 h16 h15 t)
  have h18 : ¬ p true 0 5 := fun t => c539 h t h0 _x32 h17 h13 h4
  have h19 : ¬ p true 1 5 := fun t => c17164 h h17 h11 h6 _x32 _x34 h8 h4 t h12 _x1
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : ¬ p false 1 4 := fun t => c90 h h20 _x2 _x13 t _x8 _x17
  have h23 : ¬ p false 3 4 := fun t => c94 h h20 _x2 _x13 t _x8 h21
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c15005 h t _x15 h21 h23 _x19 h9 h10 _x21 _x2 h22 _x8)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c1823 h h9 h22 h23 _x19 _x6 _x15 t _x21)
  exact c332 h _x3 _x2 h10 h21 h24 h25
theorem c17294 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c17293 h t _x13 _x3 _x32 _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1)
  have h7 : ¬ p true 1 5 := fun t => c411 h h3 h5 t h0 h6 h2
  have h8 : ¬ p true 0 5 := fun t => c419 h t h5 _x32 h2 h6 h0
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 _x13 t h9 _x17
  have h12 : ¬ p false 3 4 := fun t => c94 h h10 _x2 _x13 t _x8 h9
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c15005 h t _x15 h9 h12 _x19 h4 h1 _x21 _x2 h11 _x8)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1823 h h4 h11 h12 _x19 _x6 _x15 t _x21)
  exact c332 h _x3 _x2 h1 h9 h13 h14
theorem c17295 (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1828 h _x4 _x9 _x13 _x19 _x6 _x15 t _x21)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1830 h _x4 _x9 _x13 _x19 _x6 t _x15 _x21)
  exact c366 h _x5 _x3 h1 h2 h0 _x14
theorem c17296 (_x3 : p false 0 3) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 2 4 := fun t => c17294 h t _x3 _x32 _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c411 h h4 h6 t h1 h8 h3
  have h10 : ¬ p true 0 5 := fun t => c419 h t h6 _x32 h3 h8 h1
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c17295 h t h12 h7 _x3 _x21 _x19 h2 _x15 _x6 h5)
  have h14 : ¬ p false 3 4 := fun t => c100 h _x3 _x2 h2 h11 h13 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c1818 h h5 h7 h14 _x19 _x6 _x15 t _x21)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c1820 h h5 h7 h14 _x19 _x6 t _x15 _x21)
  exact c366 h h12 _x3 h15 h16 h0 h2
theorem c17297 (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c533 h _x24 _x22 _x31 _x40 _x41 t
  have h1 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 _x40 _x41 _x36
  exact c1457 h h1 _x28 _x34 _x35 _x29 _x37 _x38 h0
theorem c17298 (_x10 : p false 1 5) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h1 : ¬ p false 0 5 := fun t => c94 h t _x2 _x13 _x16 _x8 _x10
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c1117 h _x1 _x3 h0 h1 _x15 t _x20 _x21)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1119 h _x1 _x3 h0 h1 t _x15 _x20 _x21)
  exact c852 h h3 _x10 _x14 _x13 _x16 h2
theorem c17299 (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 2 := fun t => c393 h h0 h1 t _x36 _x42 _x40
  have h3 : ¬ p true 2 4 := fun t => c415 h h0 h1 _x31 _x42 _x36 t
  exact c17297 h _x31 h3 _x37 _x29 _x38 _x24 h2 _x35 _x40 _x41 _x36 h1
theorem c17300 (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h6 : ¬ p true 2 5 := fun t => c17287 h t _x2 _x19 h5 h4 _x15 _x6 h2 _x1
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 0 3 := fun t => c17296 h t _x32 _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c545 h h12 h10 _x32 h4 h7 t
  have h14 : ¬ p true 1 3 := fun t => c561 h h9 h12 t _x32 h1 h7
  have h15 : ¬ p true 3 4 := fun t => c549 h h12 h10 _x32 h1 h7 t
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p true 1 5 := fun t => c17299 h t h15 h14 h13 h12 h1 h6 h7 h4 h8 _x1
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c17298 h h18 t h16 h11 _x21 _x2 h5 h3 _x15 _x8 _x1
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 0 5 := fun t => c419 h t h10 _x32 h8 h20 h7
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : ¬ p false 1 4 := fun t => c74 h h22 _x2 h0 t h16 _x17
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c1828 h h2 h23 h19 _x19 _x6 _x15 t _x21)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c1830 h h2 h23 h19 _x19 _x6 t _x15 _x21)
  exact c318 h h22 _x2 h0 h25 h24 _x17
theorem c17301 (_x31 : p true 1 5) (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x13 : p false 2 4) (_x11 : p false 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 6 := fun t => c533 h _x24 h1 _x31 _x40 _x41 t
  have h3 : ¬ p true 1 3 := fun t => c557 h h0 _x24 t _x31 _x42 _x41
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17299 h _x31 _x37 h3 t _x24 _x42 _x35 _x40 _x41 _x36 _x1)
  have h6 : ¬ p false 1 4 := fun t => c830 h _x11 t _x13 _x14 _x17 h4
  have h7 : ¬ p true 1 4 := fun t => c525 h _x24 h1 t _x41 _x42 h5
  exact c9 h h6 h7
theorem c17302 (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 1 5 := fun t => c17301 h t _x24 _x37 _x13 _x11 _x42 _x17 _x35 _x40 _x14 _x41 _x36 _x1
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 _x13 t h2 _x17
  have h4 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 _x14 h2 _x11 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  exact c521 h _x24 h0 h5 _x40 _x42 h6
theorem c17303 (_x39 : p true 3 6) (_x31 : p true 1 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 3 := fun t => c513 h h0 h1 t _x39 _x42 _x40
  have h3 : ¬ p true 3 5 := fun t => c529 h h0 h1 _x31 t _x39 _x41
  exact c1461 h _x23 _x28 _x34 _x35 _x24 h2 _x37 h3
theorem c17304 (_x39 : ¬ p true 3 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c1460 h _x23 _x28 _x34 _x35 _x24 t _x37 _x39)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1458 h _x23 _x28 _x34 _x35 _x24 _x37 t _x39)
  exact c507 h _x27 _x22 h0 h1 _x40 _x41
theorem c17305 (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 2 := fun t => c17289 h t _x13 _x3 _x42 _x17 _x2 _x40 _x41 _x36 h0
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : ¬ p true 1 2 := fun t => c393 h h2 h0 t _x36 _x42 _x40
  have h4 : ¬ p true 0 3 := fun t => c17302 h t _x37 _x13 _x3 _x11 _x42 _x17 _x35 _x2 _x40 _x14 _x41 _x36 _x1
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c17304 h t h4 _x37 _x34 h1 h3 _x35 _x40 _x41 _x27 h0)
  have h6 : ¬ p true 1 3 := fun t => c513 h h2 h0 t h5 _x42 _x40
  have h7 : ¬ p true 1 5 := fun t => c17303 h h5 t h4 _x37 _x34 h1 h3 _x42 _x35 _x40 _x41 _x1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c1461 h h1 h3 _x34 _x35 h4 h6 _x37 t)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h10 : ¬ p true 1 4 := fun t => c2371 h t _x27 h8 h5 _x40 _x41 _x42
  have h11 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 _x13 t h9 _x17
  exact c9 h h11 h10
theorem c17306 (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x3 : p false 0 3) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 3 := fun t => c681 h h1 _x24 t _x36 _x42 _x40
  have h4 : ¬ p true 1 5 := fun t => c537 h _x24 h2 t _x42 _x41 _x37
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c1191 h _x29 t h4 _x32 _x23 h3 _x34 _x35)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h7 : ¬ p true 3 6 := fun t => c521 h _x24 h2 h5 _x40 _x42 t
  have h8 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 _x14 h6 h0 t
  exact c18 h h8 h7
theorem c17307 (_x31 : p true 1 5) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c531 h _x27 _x22 _x31 _x40 _x37 t
  have h1 : ¬ p true 3 5 := fun t => c527 h _x27 _x22 _x31 t _x37 _x41
  exact c1459 h _x23 _x28 _x34 _x35 _x24 _x29 h1 h0
theorem c17308 (_x34 : ¬ p true 2 4) (_x13 : p false 2 4) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 0 2 := fun t => c17289 h t _x13 _x3 h5 _x17 _x2 h4 h3 h1 h0
  have h7 : ¬ p true 1 6 := fun t => c17300 h t _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p true 1 2 := fun t => c393 h h9 h0 t h1 h5 h4
  have h11 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h13 : ¬ p true 2 5 := fun t => c17287 h t _x2 _x19 h12 h3 _x15 _x6 h11 _x1
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c17305 h t _x34 _x13 _x3 h8 h5 _x17 h13 _x2 h4 h12 h3 h1 h14 _x1)
  have h16 : ¬ p true 1 3 := fun t => c503 h h14 h0 t h15 h4 h5
  have h17 : ¬ p true 0 3 := fun t => c17306 h t h16 h15 _x34 h6 _x3 h7 h5 h13 _x2 h4 h12 h3 h1 _x1
  have h18 : ¬ p true 1 5 := fun t => c17307 h t h17 h16 h15 _x34 h6 h10 h13 h4 h3 h14 h0
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 _x13 t h19 _x17
  have h21 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 h12 h19 h8 t
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c1823 h h11 h20 t _x19 _x6 _x15 h21 _x21)
  have h25 : ¬ p true 0 5 := fun t => c517 h t h0 h22 h15 h23 h5
  have h26 : ¬ p false 0 5 := fun t => c94 h t _x2 _x13 h24 _x8 h19
  exact c5 h h26 h25
theorem c17309 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p true 1 6 := fun t => c17300 h t _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c17308 h t _x13 _x3 _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1)
  have h10 : ¬ p true 1 5 := fun t => c411 h h6 h8 t h3 h9 h5
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 _x13 t h11 _x17
  have h13 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 h4 h11 h1 t
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c1823 h h7 h12 t _x19 _x6 _x15 h13 _x21)
  have h16 : ¬ p true 0 5 := fun t => c397 h t h8 h14 h9 h5 h2
  have h17 : ¬ p false 0 5 := fun t => c94 h t _x2 _x13 h15 _x8 h11
  exact c5 h h17 h16
theorem c17310 (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p true 1 6 := fun t => c17300 h t _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 2 4 := fun t => c17309 h t _x3 _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c411 h h5 h7 t h2 h9 h4
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 h3 h11 h1 t
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c1828 h h6 t h8 _x19 _x6 _x15 h12 _x21)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c1818 h h6 h8 t _x19 _x6 _x15 h12 _x21)
  exact c100 h _x3 _x2 h3 h11 h13 h14
theorem c17311 (_x31 : p true 1 5) (_x13 : p false 2 4) (_x24 : p true 0 3) (_x11 : p false 1 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 3 4 := fun t => c537 h _x24 h0 _x31 _x42 _x41 t
  exact c17301 h _x31 _x24 h1 _x13 _x11 _x42 _x17 _x35 _x40 _x14 _x41 _x36 _x1
theorem c17312 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c8800 h _x3 _x19 _x18 _x1 _x16 t _x20 _x11 _x17 h0 _x12 _x10)
  exact c830 h _x11 h1 _x13 _x14 _x17 _x18
theorem c17313 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 3 := fun t => c17310 h t _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c681 h h1 h5 t h2 h0 h3
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c17300 h t _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h11 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h14 : ¬ p true 2 5 := fun t => c17287 h t _x2 _x19 h13 h12 _x15 _x6 h10 _x1
  have h15 : ¬ p true 1 5 := fun t => c17311 h t _x13 h5 h9 h0 _x17 h14 h3 h13 h12 h2 _x1
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c17298 h h16 _x13 t h4 _x21 _x2 h13 h11 _x15 _x8 _x1
  have h18 : ¬ p false 3 6 := fun t => c17312 h t h17 h16 _x13 h7 h4 h9 _x17 _x19 h13 h11 _x1
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c1117 h _x1 h4 h10 t _x15 h18 h11 _x21)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c1823 h h10 t h17 _x19 _x6 _x15 h18 _x21)
  exact c90 h h19 _x2 _x13 h20 _x8 _x17
theorem c17314 (_x39 : p true 3 6) (_x16 : p false 3 4) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 4 := fun t => c521 h _x24 _x22 t _x40 _x42 _x39
  have h2 : ¬ p true 0 5 := fun t => c699 h t _x24 _x39 _x36 _x34 _x40
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  exact c74 h h4 _x2 h0 h3 _x16 _x17
theorem c17315 (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p true 3 6 := fun t => c17314 h t h2 _x34 _x24 _x42 _x17 _x2 _x40 _x36 _x22
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c1237 h _x28 t _x31 _x32 _x33 _x37 _x38 h3)
  have h6 : ¬ p false 0 5 := fun t => c318 h t _x2 h0 h1 h4 _x17
  have h7 : ¬ p true 0 5 := fun t => c397 h t _x22 h5 _x34 _x36 _x42
  exact c5 h h6 h7
theorem c17316 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 1 2 := fun t => c393 h h5 h6 t h2 h7 h1
  have h9 : ¬ p true 1 6 := fun t => c17300 h t _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c17310 h t _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c681 h h5 h12 t h2 h7 h1
  have h14 : ¬ p false 2 4 := fun t => c17313 h t _x21 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c411 h h3 h6 t h1 h15 h2
  have h17 : ¬ p true 3 5 := fun t => c697 h h5 h12 t h7 h2 h15
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c17315 h t h17 h16 h15 h13 h12 h9 h8 h7 _x17 _x2 h1 h2 h6)
  have h19 : ¬ p true 0 5 := fun t => c685 h t h12 h18 h15 h2 h7
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c318 h h20 _x2 h0 h10 t _x17
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1818 h h4 h14 t _x19 _x6 _x15 h21 _x21)
  exact c17314 h h22 h23 h15 h12 h7 _x17 _x2 h1 h2 h6
theorem c17317 (_x31 : p true 1 5) (_x32 : p true 1 6) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x35 : ¬ p true 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 4 := fun t => c411 h _x27 h2 _x31 _x40 t _x36
  have h4 : ¬ p true 0 2 := fun t => c413 h t h2 _x31 _x40 _x41 _x36
  have h5 : ¬ p true 1 2 := fun t => c483 h _x27 h1 _x40 _x31 t _x36
  have h6 : ¬ p true 3 6 := fun t => c17164 h t _x35 h4 _x32 h3 h5 _x40 _x31 _x27 _x1
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c312 h t _x2 h0 _x8 h7 _x21
  have h9 : ¬ p false 1 4 := fun t => c824 h t _x8 h7 _x21 _x14 _x13
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : ¬ p true 1 3 := fun t => c10284 h h10 t
  exact c17170 h _x32 h6 h11 _x35 h12 h3 _x40 _x31 _x36 _x27 h1
theorem c17318 (_x3 : p false 0 3) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c17316 h t _x17 _x2 _x19 _x15 _x6 _x8 _x1)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h6 : ¬ p true 2 5 := fun t => c17287 h t _x2 _x19 h5 h4 _x15 _x6 h2 _x1
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 h0 t h1 _x17
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c17317 h t h12 _x13 h1 h6 _x2 h7 h5 h4 h8 h9 _x8 _x1
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 _x13 t h14 _x17
  have h16 : ¬ p false 3 6 := fun t => c316 h _x3 _x2 h0 h14 h1 t
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c1826 h h2 h15 t _x19 _x6 h11 _x15 h16)
  have h20 : ¬ p false 0 5 := fun t => c94 h t _x2 _x13 h19 _x8 h14
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h22 : ¬ p true 1 3 := fun t => c10284 h h21 t
  have h23 : ¬ p true 0 3 := fun t => c579 h h21 t h18 h12 h17 h7
  have h24 : ¬ p true 0 2 := fun t => c459 h h21 t h8 h12 h17 h7
  exact c16549 h h21 h17 h23 h24 h7 h12 h4 h18 h8 h22 h10
theorem c17319 (_x31 : p true 1 5) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c17318 h t _x13 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c17316 h t _x17 _x2 _x19 _x15 _x6 _x8 _x1)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h8 : ¬ p true 2 5 := fun t => c17287 h t _x2 _x19 h7 h6 _x15 _x6 h4 _x1
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 1 6 := fun t => c17317 h _x31 t _x13 h3 h8 _x2 h9 h7 h6 h10 h11 _x8 _x1
  have h14 : ¬ p true 3 6 := fun t => c533 h h2 h12 _x31 h9 h6 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p false 3 4 := fun t => c754 h h15 h0 _x13 t _x17 h3
  have h18 : ¬ p false 0 5 := fun t => c312 h t _x2 h0 _x8 h16 h3
  have h19 : ¬ p false 1 4 := fun t => c830 h h15 t _x13 h7 _x17 h16
  exact c1018 h _x1 h1 h18 _x6 h19 h17 _x19 h5
theorem c17320 (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h1 : ¬ p false 0 5 := fun t => c90 h t _x2 _x13 _x9 _x8 _x17
  have h2 : ¬ p false 3 6 := fun t => c824 h _x9 _x8 t _x21 _x14 _x13
  exact c1121 h _x1 _x3 h0 h1 _x11 _x15 h2 _x20
theorem c17321 (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c312 h _x5 _x2 h0 _x8 t _x21
  have h2 : ¬ p false 3 4 := fun t => c94 h _x5 _x2 _x13 t _x8 _x10
  exact c1826 h _x4 _x9 h2 _x19 _x6 _x11 _x15 h1
theorem c17322 (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 5 := fun t => c17319 h t _x13 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p false 0 3 := fun t => c17318 h t _x13 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c17316 h t _x17 _x2 _x19 _x15 _x6 _x8 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h6 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h7 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h8 : ¬ p false 1 4 := fun t => c17320 h t _x11 h3 _x13 h4 _x17 _x2 h5 h6 _x15 _x8 _x1
  have h9 : ¬ p false 0 5 := fun t => c17321 h t h8 _x11 h2 _x13 h4 _x2 _x19 _x15 _x6 h7 _x8
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c1121 h _x1 h3 h7 h9 _x11 _x15 t h6)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c1018 h _x1 h3 h9 _x6 h8 t _x19 h6)
  exact c756 h h2 h0 _x13 h11 h10 h4
theorem c17323 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x20 : ¬ p false 4 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c754 h _x11 h0 _x13 t _x17 _x21
  have h2 : ¬ p false 0 5 := fun t => c324 h t _x2 _x12 _x8 _x11 _x21
  have h3 : ¬ p false 1 4 := fun t => c826 h _x11 t _x13 _x12 _x17 _x21
  exact c1018 h _x1 _x3 h2 _x6 h3 h1 _x19 _x20
theorem c17324 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c17316 h t _x17 _x2 _x19 _x15 _x6 _x8 _x1)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h6 : ¬ p true 2 5 := fun t => c17287 h t _x2 _x19 h5 h4 _x15 _x6 h2 _x1
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 0 3 := fun t => c17318 h t _x13 _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c17322 h t _x13 _x17 _x2 _x19 _x15 _x6 _x8 _x1)
  have h15 : ¬ p false 3 4 := fun t => c754 h h14 h0 _x13 t _x17 h1
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c153 h h13 h11 t h8 h4 h16
  have h18 : ¬ p false 2 3 := fun t => c17323 h t h14 h12 _x13 h1 _x17 _x2 _x19 h3 _x6 _x8 _x1
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c179 h h10 h11 t h8 h19 h16
  have h21 : ¬ p true 1 3 := fun t => c157 h h10 h11 t h19 h8 h4
  have h22 : ¬ p true 1 4 := fun t => c175 h h13 h11 t h4 h8 h19
  have h23 : ¬ p true 0 5 := fun t => c741 h h9 t h7 h16 h19 h8
  have h24 : ¬ p true 3 5 := fun t => c725 h h9 h10 h7 t h19 h8
  have h25 : ¬ p true 5 6 := fun t => c681 h h10 h13 h19 h8 t h7
  exact c1340 h h17 h21 h22 h20 h23 h6 h24 h25
theorem c17325 (_x3 : p false 0 3) (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 h0 t _x21 _x17
  have h2 : ¬ p false 3 6 := fun t => c316 h _x3 _x2 h0 _x10 _x21 t
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c1831 h _x4 t _x13 _x19 _x6 h1 _x15 h2)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c1821 h _x4 _x13 t _x19 _x6 h1 _x15 h2)
  exact c100 h _x3 _x2 _x14 _x10 h3 h4
theorem c17326 (_x11 : ¬ p false 1 6) (_x24 : p true 0 3) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p true 0 5 := fun t => c419 h t _x22 h4 h3 h1 h2
  have h6 : ¬ p true 3 4 := fun t => c181 h _x24 _x22 h4 h3 h1 t
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : ¬ p false 3 6 := fun t => c312 h h7 _x2 h0 _x8 t _x21
  have h10 : ¬ p false 1 4 := fun t => c74 h h7 _x2 h0 t h8 _x17
  exact c1831 h _x4 h10 _x13 _x19 _x6 _x11 _x15 h9
theorem c17327 (_x32 : p true 1 6) (_x11 : p false 1 6) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c419 h t _x22 _x32 _x36 _x34 _x40
  have h1 : ¬ p true 2 3 := fun t => c187 h _x24 _x22 _x32 _x41 _x34 t
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c324 h h2 _x2 h3 _x8 _x11 _x21
theorem c17328 (_x18 : p false 3 6) (_x11 : p false 1 6) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c312 h t _x2 h0 _x8 _x18 _x21
  have h2 : ¬ p false 2 3 := fun t => c8818 h _x14 _x18 _x10 _x13 _x11 _x17 h0 _x21 t
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  exact c679 h h3 _x24 h4 _x36 _x41 _x40
theorem c17329 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h1 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h4 : ¬ p true 2 5 := fun t => c17287 h t _x2 _x19 h3 h2 _x15 _x6 h0 _x1
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c17316 h t _x17 _x2 _x19 _x15 _x6 _x8 _x1)
  have h11 : ¬ p false 2 4 := fun t => c17324 h t _x17 _x2 _x19 _x15 _x6 _x8 _x1
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c411 h h7 h9 t h5 h12 h6
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c17325 h t h14 h11 h10 _x17 _x2 _x19 h3 _x15 _x6 h0
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c695 h h7 h16 t h5 h12 h6
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c17326 h t h16 h11 h10 _x17 _x2 _x19 _x15 _x6 h0 _x8 h9)
  have h19 : ¬ p true 1 6 := fun t => c17327 h t h18 h16 h12 h10 _x2 h5 h2 h6 _x8 h9
  have h20 : ¬ p false 3 6 := fun t => c17328 h t h18 h16 h14 h11 h10 _x17 _x2 h5 h3 h2 h6 _x8
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 1 3 := fun t => c163 h h8 h9 t h21 h6 h12
  have h23 : ¬ p true 0 5 := fun t => c699 h t h16 h21 h6 h12 h5
  have h24 : ¬ p true 1 4 := fun t => c169 h h16 h9 t h12 h6 h21
  have h25 : ¬ p true 1 2 := fun t => c149 h h16 h9 t h12 h2 h21
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c1340 h h25 h22 h24 h19 h23 h4 h17 t)
  have h28 : ¬ p false 2 3 := fun t => c324 h h26 _x2 t _x8 h18 h10
  have h29 : ¬ p true 2 3 := fun t => c681 h h8 h16 t h6 h27 h5
  exact c12 h h28 h29
theorem c17330 (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x28 : ¬ p true 1 2) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 _x40 t _x36
  have h1 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 _x40 _x41 _x36
  exact c17304 h _x39 _x24 _x37 h0 h1 _x28 _x35 _x40 _x41 _x27 _x22
theorem c17331 (_x32 : p true 1 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x35 : ¬ p true 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 2 := fun t => c393 h h0 h1 t _x36 _x42 _x40
  have h3 : ¬ p true 3 4 := fun t => c547 h h0 h1 _x32 _x42 _x38 t
  have h4 : ¬ p true 0 3 := fun t => c545 h t h1 _x32 _x41 _x40 _x38
  have h5 : ¬ p true 3 6 := fun t => c541 h h0 h1 _x32 t _x38 _x40
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h7 : ¬ p true 1 5 := fun t => c17330 h t h5 h4 h3 h2 _x35 _x40 _x41 _x36 _x27 h1
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c94 h t _x2 _x13 h6 _x8 h8
  have h10 : ¬ p false 1 4 := fun t => c100 h _x3 _x2 _x14 h8 t h6
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : ¬ p true 2 4 := fun t => c419 h h11 h1 _x32 _x36 t _x40
  have h14 : ¬ p true 0 2 := fun t => c459 h h11 t _x36 _x32 h12 _x40
  exact c17165 h h3 _x29 h12 h5 _x35 h14 _x32 h13 h2 _x40 _x27
theorem c17332 (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x35 : ¬ p true 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 2 4 := fun t => c695 h _x27 _x24 _x38 _x40 t _x36
  have h2 : ¬ p true 1 4 := fun t => c525 h _x24 _x22 t _x41 _x42 _x38
  have h3 : ¬ p true 0 2 := fun t => c665 h _x24 t _x36 _x41 _x40 _x38
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c1191 h _x29 h2 t _x32 h3 _x33 h1 _x35)
  have h6 : ¬ p false 3 6 := fun t => c212 h _x3 _x2 _x13 h4 h0 t
  have h7 : ¬ p true 3 6 := fun t => c533 h _x24 _x22 h5 _x40 _x41 t
  exact c18 h h6 h7
theorem c17333 (_x31 : p true 1 5) (_x24 : ¬ p true 0 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x35 : ¬ p true 2 5) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 6 := fun t => c529 h h0 h1 _x31 _x38 t _x41
  have h3 : ¬ p true 3 4 := fun t => c527 h _x27 h1 _x31 _x38 t _x41
  exact c17330 h _x31 h2 _x24 h3 _x28 _x35 _x40 _x41 _x36 _x27 h1
theorem c17334 (_x3 : p false 0 3) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x35 : ¬ p true 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 2 := fun t => c393 h h0 h1 t _x36 _x42 _x40
  have h3 : ¬ p true 2 3 := fun t => c725 h _x27 h0 _x40 _x38 t _x36
  have h4 : ¬ p true 1 6 := fun t => c17331 h t _x3 _x13 _x42 _x29 _x38 _x35 _x2 _x40 _x14 _x41 _x36 _x27 _x8 _x1
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 0 3 := fun t => c17332 h t h4 _x3 _x13 _x42 h3 _x29 _x38 _x35 _x2 _x40 _x41 _x36 _x27 h1
  have h7 : ¬ p true 1 5 := fun t => c17333 h t h6 h2 _x38 _x35 _x40 _x41 _x36 _x27 _x1
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 _x14 h8 h5 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c2332 h t _x38 _x42 _x41 _x40 h10
  have h12 : ¬ p true 1 4 := fun t => c519 h _x27 h1 t _x40 _x38 h10
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  exact c100 h _x3 _x2 _x14 h8 h14 h13
theorem c17335 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : ¬ p false 3 5 := fun t => c17329 h t _x2 _x19 _x15 _x6 _x8 _x1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c725 h h3 h4 h2 h6 t h1
  have h8 : ¬ p true 1 3 := fun t => c6727 h h5 _x6 t
  have h9 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h10 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h13 : ¬ p true 2 5 := fun t => c17287 h t _x2 _x19 h12 h11 _x15 _x6 h9 _x1
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p false 0 3 := fun t => c17334 h t _x13 h0 h8 h6 h13 _x2 h2 h12 h11 h1 h3 _x8 _x1
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c1068 h _x1 h15 h9 _x6 t h5 _x19 _x21)
  have h18 : ¬ p true 2 4 := fun t => c695 h h3 h16 h6 h2 t h1
  have h19 : ¬ p true 1 6 := fun t => c545 h h16 h14 t h11 h2 h6
  have h20 : ¬ p true 1 4 := fun t => c525 h h16 h14 t h11 h0 h6
  have h21 : ¬ p true 0 2 := fun t => c665 h h16 t h1 h11 h2 h6
  have h22 : ¬ p false 3 4 := fun t => c17298 h h17 _x13 t h15 _x21 _x2 h12 h10 _x15 _x8 _x1
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c1191 h h8 h20 t h19 h21 h7 h18 h13)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  exact c527 h h3 h14 h23 h6 h24 h11
theorem c17336 (_x32 : p true 1 6) (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x38 : p true 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : ¬ p true 0 3 := fun t => c695 h h2 t _x38 h1 h3 h0
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 1 5 := fun t => c411 h h2 h6 t h1 h3 h0
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h11 : ¬ p true 3 4 := fun t => c547 h h10 h6 _x32 h9 _x38 t
  have h12 : ¬ p true 0 5 := fun t => c419 h t h6 _x32 h0 h3 h1
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : ¬ p false 1 4 := fun t => c100 h h5 _x2 _x14 h8 t h13
  exact c17295 h h15 h14 _x13 h5 _x21 _x19 _x14 _x15 _x6 _x4
theorem c17337 (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 3 5 := fun t => c17329 h t _x2 _x19 _x15 _x6 _x8 _x1
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 2 4 := fun t => c17335 h t _x21 _x2 _x19 _x15 _x6 _x8 _x1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c411 h h5 h7 t h2 h9 h4
  have h11 : ¬ p true 0 3 := fun t => c695 h h5 t h1 h2 h9 h4
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : ¬ p true 1 6 := fun t => c17336 h t h8 _x21 h1 _x2 _x19 h3 _x15 _x6 h6 _x1
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c332 h h13 _x2 h3 h12 h15 t
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c1828 h h6 t h8 _x19 _x6 _x15 h16 _x21)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c1818 h h6 h8 t _x19 _x6 _x15 h16 _x21)
  exact c100 h h13 _x2 h3 h12 h17 h18
theorem c17338 (_x3 : p false 0 3) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x35 : ¬ p true 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 _x14 _x21 t _x8
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c17317 h t h4 _x13 _x21 _x35 _x2 _x40 _x14 _x41 _x36 _x27 _x8 _x1
  have h6 : ¬ p true 3 6 := fun t => c541 h h1 h2 h4 t _x38 _x40
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  exact c316 h _x3 _x2 h0 h7 _x21 h8
theorem c17339 (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c17337 h t _x2 _x19 _x15 _x6 _x8 _x1)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : ¬ p false 3 5 := fun t => c17329 h t _x2 _x19 _x15 _x6 _x8 _x1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c725 h h3 h4 h2 h6 t h1
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 1 3 := fun t => c6727 h h5 _x6 t
  have h10 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h11 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h14 : ¬ p true 2 5 := fun t => c17287 h t _x2 _x19 h13 h12 _x15 _x6 h10 _x1
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p false 0 3 := fun t => c17338 h t _x13 h0 h6 h14 _x2 h2 h13 h12 h1 h3 _x8 _x1
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c695 h h3 h17 h6 h2 t h1
  have h19 : ¬ p true 1 6 := fun t => c545 h h17 h15 t h12 h2 h6
  have h20 : ¬ p true 0 2 := fun t => c665 h h17 t h1 h12 h2 h6
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : ¬ p false 3 4 := fun t => c802 h h21 _x8 t _x13 h13 h0
  have h23 : ¬ p false 0 5 := fun t => c324 h t _x2 h8 _x8 h21 h0
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c1018 h _x1 h16 h23 _x6 t h22 _x19 h11)
  have h26 : ¬ p true 1 5 := fun t => c527 h h3 h15 t h6 h24 h12
  have h27 : ¬ p false 3 6 := fun t => c824 h h25 _x8 t h0 h13 _x13
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c1191 h h9 t h26 h19 h20 h7 h18 h14)
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c18 h h27 t)
  exact c519 h h3 h15 h28 h2 h6 h29
theorem c17340 (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 3 5 := fun t => c17329 h t _x2 _x19 _x15 _x6 _x8 _x1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c17337 h t _x2 _x19 _x15 _x6 _x8 _x1)
  have h10 : ¬ p false 2 4 := fun t => c17339 h t _x2 _x19 _x15 _x6 _x8 _x1
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c411 h h4 h6 t h1 h11 h3
  have h13 : ¬ p true 0 3 := fun t => c695 h h4 t h8 h1 h11 h3
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 3 6 := fun t => c316 h h15 _x2 h0 h14 h9 t
  have h17 : ¬ p false 1 6 := fun t => c336 h h15 _x2 h2 h9 t _x8
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  exact c541 h h5 h6 h19 h18 h8 h1
theorem c17341 (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c1122 h _x1 _x2 _x4 _x5 _x15 t _x20 _x21)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c1124 h _x1 _x2 _x4 _x5 t _x15 _x20 _x21)
  have h6 : ¬ p false 3 5 := fun t => c830 h h5 _x9 _x13 _x14 t h4
  have h7 : ¬ p false 3 4 := fun t => c852 h h5 _x10 _x14 _x13 t h4
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  exact c667 h h3 h1 h2 h0 h8 h9
theorem c17342 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x2 : ¬ p false 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 1 4 := fun t => c401 h h0 h1 t _x40 h3 h2
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p true 1 5 := fun t => c413 h h0 h1 t _x40 h6 h2
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c17341 h t _x13 h5 _x21 h8 _x2 _x14 _x20 _x15 h9 _x1)
  have h11 : ¬ p false 0 3 := fun t => c110 h h10 t _x8 h5 _x13 _x14
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c1132 h _x1 _x2 h11 h9 _x15 t _x20 _x21)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1134 h _x1 _x2 h11 h9 t _x15 _x20 _x21)
  have h15 : ¬ p true 3 5 := fun t => c665 h h12 h0 h2 h6 _x40 t
  have h16 : ¬ p false 3 5 := fun t => c830 h h14 h5 _x13 _x14 t h13
  exact c17 h h16 h15
theorem c17343 (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 5 := fun t => c665 h _x24 _x23 _x36 _x41 _x40 t
  have h1 : ¬ p true 2 3 := fun t => c681 h _x25 _x24 t _x36 _x42 _x40
  have h2 : ¬ p true 3 4 := fun t => c669 h _x24 _x23 _x36 _x42 _x40 t
  have h3 : ¬ p true 3 6 := fun t => c641 h _x24 _x23 _x34 _x40 _x42 t
  exact c1237 h _x28 _x30 _x31 _x32 h1 h2 h0 h3
theorem c17344 (_x39 : p true 3 6) (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c739 h _x27 _x26 _x40 _x34 t _x39
  have h1 : ¬ p true 3 4 := fun t => c659 h _x26 _x23 _x36 _x39 t _x40
  exact c1241 h _x28 _x30 _x31 _x32 _x24 h0 h1 _x38
theorem c17345 (_x26 : p true 0 5) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) (_x24 : ¬ p true 0 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x36 : p true 2 6) : False := by
  have h0 : ¬ p true 3 6 := fun t => c17344 h t _x26 _x38 _x24 _x32 _x34 _x30 _x28 _x31 _x23 _x40 _x36 _x27
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1239 h _x28 _x30 _x31 _x32 _x24 t _x38 h0)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c1238 h _x28 _x30 _x31 _x32 _x24 t _x38 h0)
  exact c741 h _x27 _x26 _x40 h2 h1 _x36
theorem c17346 (_x5 : p false 0 5) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 h0 _x14
  have h2 : ¬ p false 3 6 := fun t => c366 h _x5 _x3 t _x11 h0 _x14
  exact c1818 h _x4 _x13 h1 _x19 _x6 _x15 h2 _x21
theorem c17347 (_x38 : p true 3 5) (_x24 : ¬ p true 0 3) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 2 3 := fun t => c725 h _x27 _x25 _x40 _x38 t _x36
  have h1 : ¬ p true 3 6 := fun t => c661 h _x25 _x23 _x36 t _x38 _x40
  have h2 : ¬ p true 3 4 := fun t => c667 h _x25 _x23 _x36 _x42 _x38 t
  exact c1240 h _x28 _x30 _x31 _x32 _x24 h0 h2 h1
theorem c17348 (_x21 : ¬ p false 5 6) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 2 := fun t => c17340 h t _x19 _x15 _x6 _x8 _x1
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 1 5 := fun t => c413 h h6 h4 t h0 h2 h3
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : ¬ p true 1 2 := fun t => c393 h h11 h4 t h3 h12 h0
  have h14 : ¬ p true 1 4 := fun t => c401 h h6 h4 t h0 h12 h3
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c17342 h t _x21 h5 h0 h8 h1 _x15 _x8 _x1
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c429 h h6 h4 t h12 h0 h17
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p true 0 3 := fun t => c17343 h t h18 h17 h14 h13 h12 h7 h6 h0 h2 h3 h11
  have h21 : ¬ p true 3 5 := fun t => c17347 h t h20 h18 h14 h13 h12 h7 h6 h0 h3 h9 h11
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : ¬ p true 0 5 := fun t => c17345 h t h21 h9 h20 h18 h17 h14 h13 h7 h6 h0 h3
  have h24 : ¬ p false 0 5 := fun t => c17346 h t h22 h19 h16 h15 _x21 _x19 h8 _x15 _x6 h10
  exact c5 h h24 h23
theorem c17351 (_x30 : p true 1 4) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x36 : p true 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c221 h _x24 _x23 _x36 _x32 _x30 t
  have h2 : ¬ p true 0 5 := fun t => c459 h t _x23 _x36 _x32 _x30 _x40
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  exact c124 h h4 _x3 h3 _x13 h0 _x10
theorem c17352 (_x9 : p false 1 4) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 1 5 := fun t => c413 h _x23 h2 t _x40 h0 h1
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c824 h _x9 _x8 t _x21 _x14 _x13
  have h6 : ¬ p false 0 5 := fun t => c110 h t _x3 _x8 _x9 _x13 _x14
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : ¬ p false 3 4 := fun t => c14441 h _x13 _x1 _x20 _x14 h6 _x9 _x3 _x21 h4 _x15 t _x8
  have h10 : ¬ p true 3 4 := fun t => c659 h h8 _x23 h1 h7 t _x40
  exact c16 h h9 h10
theorem c17353 (_x32 : p true 1 6) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 5 6 := fun t => c401 h _x23 h1 _x30 _x40 t _x36
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : ¬ p true 0 5 := fun t => c459 h t _x23 _x36 _x32 _x30 _x40
  have h6 : ¬ p true 0 3 := fun t => c17351 h _x30 t _x32 _x3 _x13 h3 _x23 _x40 _x36
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : ¬ p false 3 4 := fun t => c124 h h7 _x3 t _x13 h0 h3
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c173 h _x23 h1 _x30 h9 t _x36
  have h11 : ¬ p true 1 3 := fun t => c219 h h4 _x23 _x36 _x32 t h9
  exact c15114 h _x32 _x31 h5 h6 h2 h10 _x23 _x40 _x27 _x30 h9 h11
theorem c17354 (_x3 : p false 0 3) (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c17348 h t _x19 _x15 _x6 _x8 _x1)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 0 2 := fun t => c17340 h t _x19 _x15 _x6 _x8 _x1
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c413 h h8 h6 t h2 h4 h5
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p false 1 4 := fun t => c17352 h t _x3 _x13 h1 h8 h2 h10 h3 _x15 _x8 _x1
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c17353 h t h13 _x3 _x13 h9 h8 h2 h5 h11 _x1
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c802 h h15 _x8 t _x13 h10 h1
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1023 h _x1 h7 t _x6 h12 h16 _x19 h3)
  have h19 : ¬ p true 3 6 := fun t => c173 h h8 h6 h13 h17 t h5
  have h20 : ¬ p false 3 6 := fun t => c366 h h18 _x3 t h15 h0 h10
  exact c18 h h20 h19
theorem c17355 (_x9 : p false 1 4) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 3 6 := fun t => c824 h _x9 _x8 t _x21 _x14 _x13
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c1136 h _x1 _x2 _x3 h1 t _x15 h4 _x20)
  have h6 : ¬ p false 3 4 := fun t => c802 h h5 _x8 t _x13 _x14 _x21
  have h7 : ¬ p false 2 3 := fun t => c826 h h5 _x9 _x13 t _x17 _x21
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  exact c179 h h2 h3 _x32 h0 h9 h8
theorem c17356 (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : ¬ p false 1 6 := fun t => c802 h t _x8 _x16 _x13 _x14 _x21
  have h3 : ¬ p false 3 6 := fun t => c756 h _x10 h0 _x13 _x16 t _x21
  exact c1136 h _x1 _x2 _x3 h1 h2 _x15 h3 _x20
theorem c17357 (_x13 : p false 2 4) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c17348 h t _x19 _x15 _x6 _x8 _x1)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 0 2 := fun t => c17340 h t _x19 _x15 _x6 _x8 _x1
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c413 h h7 h5 t h1 h3 h4
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p false 0 3 := fun t => c17354 h t _x13 _x19 _x15 _x6 _x8 _x1
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c665 h h13 h7 h4 h3 h1 t
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c17356 h t h12 _x13 h0 h9 h6 h10 h2 _x15 _x8 _x1
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1028 h _x1 h6 h12 _x6 t h16 _x19 h2)
  have h19 : ¬ p true 5 6 := fun t => c669 h h13 h7 h4 t h1 h17
  have h20 : ¬ p true 1 3 := fun t => c161 h h7 h5 t h17 h3 h4
  have h21 : ¬ p true 1 2 := fun t => c153 h h13 h5 t h4 h3 h17
  have h22 : ¬ p false 3 6 := fun t => c824 h h18 _x8 t h0 h10 _x13
  have h23 : ¬ p true 1 6 := fun t => c17355 h h18 t h15 h12 _x13 h0 h6 h10 h2 _x15 _x8 _x1
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : ¬ p true 1 4 := fun t => c173 h h7 h5 t h17 h24 h4
  have h26 : ¬ p true 0 5 := fun t => c659 h t h7 h4 h24 h17 h1
  exact c16741 h h1 h26 h19 h25 h23 h7 h13 h21 h17 h4 h3 h20 h11
theorem c17358 (_x24 : p true 0 3) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 1 3 := fun t => c217 h _x24 _x23 _x34 _x41 _x32 t
  have h5 : ¬ p true 2 3 := fun t => c187 h _x24 h3 _x32 _x41 _x34 t
  have h6 : ¬ p true 3 4 := fun t => c181 h _x24 h3 _x32 _x36 _x34 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c12319 h _x42 _x23 h4 _x32 t h5 _x26 h2 h6 _x36 h3 _x41)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : ¬ p true 1 4 := fun t => c169 h _x24 h3 t _x34 _x36 h7
  have h10 : ¬ p false 1 4 := fun t => c122 h h1 _x3 h8 t h0 _x14
  exact c9 h h10 h9
theorem c17359 (_x37 : p true 3 4) (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c419 h t _x22 _x32 _x36 _x34 _x40
  have h1 : ¬ p true 1 5 := fun t => c413 h _x23 _x22 t _x40 _x41 _x36
  have h2 : ¬ p true 1 3 := fun t => c161 h _x23 _x22 t _x37 _x41 _x36
  exact c12359 h _x32 h1 _x23 h0 _x40 _x34 _x24 _x37 _x22 _x41 h2
theorem c17360 (_x32 : p true 1 6) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 5 := fun t => c413 h _x23 h1 t _x40 _x41 _x36
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p true 2 5 := fun t => c421 h h3 h1 _x32 _x36 t _x40
  have h5 : ¬ p true 5 6 := fun t => c429 h _x23 h1 _x32 t _x40 _x34
  have h6 : ¬ p true 0 5 := fun t => c419 h t h1 _x32 _x36 _x34 _x40
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 0 3 := fun t => c17358 h t h6 h5 _x32 _x3 _x34 _x23 _x14 _x41 _x36 _x1
  have h9 : ¬ p true 3 4 := fun t => c17359 h t h8 _x32 _x34 _x23 _x40 _x41 _x36 h1
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c122 h h7 _x3 h10 t h0 _x14
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c14461 h h4 h1 t _x34 _x23 _x41 h6 h12 h8 _x36 _x27 h9)
  have h14 : ¬ p true 3 6 := fun t => c223 h h3 _x23 _x36 t h13 h12
  have h15 : ¬ p true 2 3 := fun t => c157 h h3 h1 h13 t _x36 _x41
  exact c1695 h h8 h15 h9 h14 h6 h2 h4 h5
theorem c17364 (_x16 : p false 3 4) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c122 h t _x3 _x16 _x9 h0 _x14
  have h2 : ¬ p false 3 6 := fun t => c774 h _x9 h0 _x14 _x21 t _x16
  have h3 : ¬ p false 2 3 := fun t => c834 h _x11 _x9 _x16 t _x14 _x21
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  exact c631 h h4 _x23 h6 h5 _x41 _x40
theorem c17365 (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p true 1 6 := fun t => c17360 h t _x3 h5 h4 h3 _x14 h2 _x36 h1 _x1
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c1022 h _x1 _x2 t _x6 _x13 _x16 _x19 _x20)
  have h12 : ¬ p true 1 3 := fun t => c161 h h4 h9 t h10 h2 _x36
  have h13 : ¬ p false 2 3 := fun t => c356 h h11 _x3 t h0 h7 _x21
  have h14 : ¬ p false 3 6 := fun t => c366 h h11 _x3 t h7 h0 _x14
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 1 4 := fun t => c171 h h1 h9 t h10 h15 _x36
  have h18 : ¬ p true 1 2 := fun t => c143 h h1 h9 t h15 h10 h2
  have h19 : ¬ p true 5 6 := fun t => c633 h h8 h4 h15 h16 t h3
  have h20 : ¬ p true 2 5 := fun t => c723 h h1 h8 h3 t h15 h16
  exact c17237 h h19 h20 h8 h15 h18 h6 h17 h12 h5 h16 h4 _x36 h1
theorem c17366 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 1 6 := fun t => c17360 h t _x3 h1 h2 h3 _x14 h4 _x36 h5 _x1
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c17365 h t _x3 _x13 _x21 _x2 _x19 _x14 _x20 _x36 _x6 _x1)
  have h10 : ¬ p false 1 4 := fun t => c17364 h h9 t h8 _x3 _x21 h2 h3 _x14 h4
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c1024 h _x1 _x2 t _x6 h10 _x13 _x19 _x20)
  have h13 : ¬ p false 2 3 := fun t => c356 h h12 _x3 t h0 h8 _x21
  have h14 : ¬ p false 3 6 := fun t => c366 h h12 _x3 t h8 h0 _x14
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  exact c177 h h2 h6 h11 h4 h16 h15
theorem c17367 (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h2 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 0 2 := fun t => c17340 h t _x19 _x15 _x6 _x8 _x1
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c17348 h t _x19 _x15 _x6 _x8 _x1)
  have h12 : ¬ p false 2 4 := fun t => c17357 h t _x19 _x15 _x6 _x8 _x1
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c17366 h t h12 h11 h9 _x19 h1 h2 h4 _x6 _x1
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c1027 h _x1 h9 h14 _x6 h12 t _x19 h2)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c1029 h _x1 h9 h14 _x6 t h12 _x19 h2)
  have h18 : ¬ p true 3 5 := fun t => c665 h h15 h10 h4 h3 h8 t
  have h19 : ¬ p false 3 6 := fun t => c774 h h17 h0 h1 h11 t h16
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1136 h _x1 h9 h14 h5 t _x15 h19 h2)
  have h22 : ¬ p true 2 5 := fun t => c701 h h6 h15 h20 h4 t h8
  have h23 : ¬ p true 5 6 := fun t => c641 h h15 h10 h13 h8 t h20
  have h24 : ¬ p true 1 3 := fun t => c163 h h6 h7 t h20 h4 h13
  have h25 : ¬ p true 1 2 := fun t => c149 h h15 h7 t h13 h3 h20
  have h26 : ¬ p true 0 5 := fun t => c699 h t h15 h20 h4 h13 h8
  have h27 : ¬ p true 1 4 := fun t => c169 h h15 h7 t h13 h4 h20
  have h28 : ¬ p false 2 3 := fun t => c834 h h21 h17 h16 t h1 h11
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c1340 h h25 h24 h27 t h26 h22 h18 h23)
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c12 h h28 t)
  exact c187 h h15 h7 h29 h3 h13 h30
theorem c17368 (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : ¬ p true 3 6 := fun t => c17164 h t _x35 _x23 _x32 _x34 _x28 _x40 _x31 _x27 _x1
  exact c17166 h _x29 _x30 h1 _x35 _x23 _x32 _x34 _x28 _x40 _x31 _x27 h0
theorem c17369 (_x42 : p true 5 6) (_x11 : p false 1 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x13 : p false 2 4) (_x35 : ¬ p true 2 5) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : ¬ p true 1 2 := fun t => c483 h _x27 h0 _x40 _x31 t _x36
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 2 := fun t => c413 h t h2 _x31 _x40 _x41 _x36
  have h4 : ¬ p true 2 4 := fun t => c411 h _x27 h2 _x31 _x40 t _x36
  have h5 : ¬ p true 3 5 := fun t => c17334 h _x3 _x13 _x42 _x29 t _x35 _x2 _x40 _x14 _x41 _x36 _x27 _x8 _x1
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c17311 h _x31 _x13 t _x11 _x42 h6 _x35 _x40 _x14 _x41 _x36 _x1
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c17305 h t h4 _x13 _x3 _x11 _x42 h6 _x35 _x2 _x40 _x14 _x41 _x36 _x27 _x1)
  exact c17307 h _x31 h7 _x29 h8 h4 h3 h1 _x35 _x40 _x41 _x27 h2
theorem c17370 (_x11 : p false 1 6) (_x29 : ¬ p true 1 3) (_x1 : ¬ p false 0 1) (_x31 : p true 1 5) (_x13 : p false 2 4) (_x35 : ¬ p true 2 5) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c17369 h t _x11 _x29 _x31 _x13 _x35 _x3 _x40 _x2 _x14 _x41 _x36 _x27 _x8 _x1
  have h1 : ¬ p false 5 6 := fun t => c336 h _x3 _x2 _x14 t _x11 _x8
  exact c21 h h1 h0
theorem c17371 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 _x14 _x19 t _x8
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c399 h _x27 h1 h3 _x40 t _x36
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 _x13 _x19 t _x8
  have h7 : ¬ p false 0 5 := fun t => c106 h t _x3 _x8 h0 _x13 _x19
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : ¬ p true 2 4 := fun t => c411 h _x27 h1 h8 _x40 t _x36
  have h11 : ¬ p true 0 2 := fun t => c413 h t h1 h8 _x40 _x41 _x36
  have h12 : ¬ p true 1 2 := fun t => c483 h _x27 h5 _x40 h8 t _x36
  have h13 : ¬ p true 1 3 := fun t => c10284 h h9 t
  have h14 : ¬ p true 1 6 := fun t => c17368 h t h13 h12 h11 h10 h8 h4 h3 _x40 _x27 _x1
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  exact c17370 h h15 h13 _x1 h8 _x13 h4 _x3 _x40 _x2 _x14 _x41 _x36 _x27 _x8
theorem c17372 (_x21 : ¬ p false 5 6) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1835 h _x4 _x9 _x13 _x16 _x6 t _x15 _x21)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1833 h _x4 _x9 _x13 _x16 _x6 _x15 t _x21)
  exact c332 h _x3 _x2 _x14 _x10 h0 h1
theorem c17373 (_x3 : p false 0 3) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t _x15 _x6 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h3 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 h2 h1 t _x8
  have h10 : ¬ p false 2 4 := fun t => c17371 h t _x3 _x40 _x2 h1 h2 h4 h5 h6 _x8 _x1
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c411 h h6 h8 t _x40 h11 h5
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c80 h _x3 _x2 h0 h13 h1 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c17372 h t h14 h13 h10 h9 _x3 _x2 h2 _x15 _x6 h7)
  have h16 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 h2 h15 t _x8
  have h17 : ¬ p false 3 6 := fun t => c316 h _x3 _x2 h0 h13 h15 t
  exact c1836 h h7 h9 h10 h14 _x6 h16 _x15 h17
theorem c17374 (_x9 : p false 1 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h1 : ¬ p false 0 5 := fun t => c82 h t _x2 _x12 _x8 _x9 _x19
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1119 h _x1 _x3 h0 h1 t _x15 _x20 _x21)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c1117 h _x1 _x3 h0 h1 _x15 t _x20 _x21)
  exact c842 h h2 _x9 _x19 _x14 _x12 h3
theorem c17375 (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 2 3 := fun t => c681 h h5 h1 t h3 h7 _x40
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c17374 h t h9 _x21 _x3 _x2 _x19 _x14 _x20 _x15 _x8 _x1
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c525 h h1 h6 h11 h2 h7 t
  have h13 : ¬ p true 3 6 := fun t => c521 h h1 h6 h11 _x40 h7 t
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c17253 h t _x13 _x21 _x3 h14 _x19 _x20 _x15 h4 _x1)
  have h17 : ¬ p false 1 6 := fun t => c758 h t h0 _x13 _x19 h14 h15
  have h18 : ¬ p false 3 4 := fun t => c70 h h16 _x2 h0 _x8 t _x19
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  exact c549 h h1 h6 h19 h7 _x40 h20
theorem c17376 (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p false 3 5 := fun t => c17320 h _x9 _x11 _x3 _x13 _x21 t _x2 _x14 _x20 _x15 _x8 _x1
  have h5 : ¬ p true 3 5 := fun t => c545 h h0 h2 h3 h1 _x40 t
  exact c17 h h4 h5
theorem c17377 (_x9 : p false 1 4) (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c17375 h t _x13 _x3 _x40 _x2 _x19 _x14 _x20 _x15 _x8 _x1)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c17376 h t _x9 h0 _x13 _x3 _x40 _x2 _x14 _x20 _x15 _x8 _x1)
  have h3 : ¬ p false 2 3 := fun t => c790 h h2 _x8 t _x13 _x19 h0
  have h4 : ¬ p false 3 4 := fun t => c802 h h2 _x8 t _x13 _x14 h0
  have h5 : ¬ p false 0 5 := fun t => c444 h t _x2 _x13 _x9 h2 h0
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  exact c741 h _x27 h8 _x40 h7 h6 h1
theorem c17378 (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c17375 h t _x13 _x3 _x40 _x2 _x19 _x14 _x20 _x15 _x8 _x1)
  have h8 : ¬ p false 3 6 := fun t => c760 h _x8 h0 _x13 _x19 h7 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c533 h h1 h6 t _x40 h2 h9
  have h11 : ¬ p false 1 4 := fun t => c17377 h t _x13 _x3 _x40 _x2 _x19 _x14 _x20 _x15 _x27 _x8 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c175 h h1 h6 h12 h2 h3 t
  have h14 : ¬ p true 5 6 := fun t => c521 h h1 h6 h12 _x40 t h9
  have h15 : ¬ p true 3 5 := fun t => c519 h _x27 h6 h12 _x40 t h9
  have h16 : ¬ p true 2 4 := fun t => c169 h h1 h6 h12 t h3 h9
  have h17 : ¬ p true 1 2 := fun t => c249 h h5 h1 h9 h3 t h12
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h19 : ¬ p false 1 6 := fun t => c790 h t _x8 h18 _x13 _x19 h7
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c1121 h _x1 _x3 h4 t h19 _x15 h8 _x20)
  have h22 : ¬ p true 0 5 := fun t => c579 h t h1 h9 h20 h12 _x40
  have h23 : ¬ p false 3 4 := fun t => c70 h h21 _x2 h0 _x8 t _x19
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c1560 h t h17 h13 h16 h22 h10 h15 h14)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  exact c173 h h24 h6 h12 h25 h9 h3
theorem c17379 (_x21 : ¬ p false 5 6) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t _x15 _x6 _x8 _x1)
  have h7 : ¬ p false 0 3 := fun t => c17373 h t _x40 _x2 _x15 _x6 _x8 _x1
  have h8 : ¬ p false 2 4 := fun t => c17378 h t h7 _x40 _x2 h6 h5 h4 _x15 h1 _x8 _x1
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c411 h h1 h3 t _x40 h9 h2
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h13 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h16 : ¬ p true 2 3 := fun t => c681 h h14 h12 t h2 h15 _x40
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c17374 h t h17 _x21 h7 _x2 h6 h5 h4 _x15 _x8 _x1
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c521 h h12 h3 h19 _x40 h15 t
  have h21 : ¬ p true 0 5 := fun t => c397 h t h3 h19 h9 h2 h15
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h24 : ¬ p false 1 6 := fun t => c328 h h23 _x2 h17 h22 t h11
  have h25 : ¬ p false 3 4 := fun t => c70 h h23 _x2 h0 _x8 t h6
  exact c1835 h h13 h18 h8 h25 _x6 h24 _x15 _x21
theorem c17380 (_x32 : p true 1 6) (_x9 : p false 1 4) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 3 := fun t => c187 h _x24 _x22 _x32 _x41 _x34 t
  have h1 : ¬ p true 0 5 := fun t => c419 h t _x22 _x32 _x36 _x34 _x40
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  exact c82 h h3 _x2 h2 _x8 _x9 _x19
theorem c17381 (_x9 : p false 1 4) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x38 : ¬ p true 3 5) (_x13 : ¬ p false 2 4) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 1 6 := fun t => c17380 h t _x9 h1 _x24 _x40 _x2 _x19 _x41 _x36 _x8 h3
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c17328 h t h5 _x24 _x10 _x13 _x21 h0 _x2 _x40 _x14 _x41 _x36 _x8
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c701 h h2 _x24 h7 _x36 t _x40
  have h9 : ¬ p true 0 5 := fun t => c699 h t _x24 h7 _x36 h1 _x40
  have h10 : ¬ p true 1 4 := fun t => c169 h _x24 h3 t h1 _x36 h7
  have h11 : ¬ p true 1 3 := fun t => c163 h h2 h3 t h7 _x36 h1
  have h12 : ¬ p true 1 2 := fun t => c149 h _x24 h3 t h1 _x41 h7
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c1340 h h12 h11 h10 h4 h9 h8 _x38 t)
  have h15 : ¬ p false 2 3 := fun t => c82 h h13 _x2 t _x8 _x9 _x19
  have h16 : ¬ p true 2 3 := fun t => c681 h h2 _x24 t _x36 h14 _x40
  exact c12 h h15 h16
theorem c17382 (_x40 : p true 4 5) (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t _x15 _x6 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t _x15 _x6 _x8 _x1)
  have h3 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 3 := fun t => c17373 h t _x40 _x2 _x15 _x6 _x8 _x1
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c17378 h t h8 _x40 _x2 h1 h2 h3 _x15 h6 _x8 _x1
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c411 h h6 h7 t _x40 h11 h5
  have h13 : ¬ p true 3 5 := fun t => c695 h h6 h9 t _x40 h11 h5
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c17379 h t _x40 _x2 _x15 _x6 _x8 _x1)
  have h17 : ¬ p false 1 4 := fun t => c17381 h t h16 h14 h13 h10 h9 _x40 _x2 h1 h2 h4 h5 _x8 _x1
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c175 h h9 h7 h18 h4 h5 t
  have h20 : ¬ p true 3 6 := fun t => c169 h h9 h7 h18 h11 h5 t
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : ¬ p false 0 5 := fun t => c312 h t _x2 h0 _x8 h22 h16
  have h24 : ¬ p false 1 6 := fun t => c8818 h h2 h22 h14 h10 t h15 h0 h16 h21
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  exact c419 h h25 h7 h26 h5 h11 _x40
theorem c17385 (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h1 : ¬ p true 3 5 := fun t => c507 h h0 _x22 _x29 t _x40 _x41
  have h2 : ¬ p true 3 4 := fun t => c503 h h0 _x22 _x29 t _x40 _x42
  exact c1443 h _x23 _x34 _x35 _x36 _x24 h2 h1 _x39
theorem c17386 (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10884 h _x34 t _x29)
  have h7 : ¬ p true 0 3 := fun t => c555 h h6 t _x29 _x31 _x40 _x41
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c17385 h t h7 _x34 _x41 _x42 _x35 _x39 _x23 _x29 _x36 _x40
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c270 h h4 h10 h0 h5 h1 t
  have h12 : ¬ p false 0 4 := fun t => c4881 h t h8 h10 h2
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  exact c605 h h6 h14 _x40 h13 _x29 _x32
theorem c17387 (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 3 := fun t => c791 h _x32 _x29 t _x34 _x40 _x42
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : ¬ p false 3 5 := fun t => c270 h h3 h5 h0 h4 _x18 t
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h6 t _x29)
  have h9 : ¬ p true 0 4 := fun t => c605 h h8 t _x40 h7 _x29 _x32
  have h10 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 h7
  have h11 : ¬ p true 0 3 := fun t => c555 h h8 t _x29 _x31 _x40 _x41
  exact c959 h _x22 h11 h9 h2 h10 h1 _x35 _x36
theorem c17388 (_x27 : p true 0 6) (_x24 : ¬ p true 0 3) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c507 h _x27 _x22 _x29 t _x40 _x41
  have h1 : ¬ p true 1 2 := fun t => c383 h _x27 _x22 t _x34 _x40 _x42
  have h2 : ¬ p true 3 4 := fun t => c503 h _x27 _x22 _x29 t _x40 _x42
  exact c1448 h _x23 h1 _x35 _x36 _x24 h2 h0 _x39
theorem c17389 (_x4 : p false 0 4) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x13 : ¬ p false 2 4) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c728 h _x5 _x4 t _x18 _x12 _x14
  have h1 : ¬ p false 3 4 := fun t => c720 h _x5 _x4 t _x18 _x15 _x14
  exact c1267 h _x1 _x8 _x10 _x11 _x13 h1 _x19 h0
theorem c17390 (_x24 : ¬ p true 0 3) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x10 : ¬ p false 1 5) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : ¬ p false 1 6 := fun t => c366 h h5 h8 h2 t h0 h1
  have h10 : ¬ p true 0 6 := fun t => c17388 h t _x24 _x22 _x34 _x41 _x42 _x35 _x39 _x23 _x29 _x36 h7
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h10 _x29)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t h10 _x29
  have h14 : ¬ p false 0 1 := fun t => c266 h h11 t h0 h1 h12 h2
  have h15 : ¬ p false 1 3 := fun t => c374 h h11 h5 h1 h0 t h2
  have h16 : ¬ p false 0 4 := fun t => c17389 h t h15 h14 h13 h9 _x12 _x10 h1 h2 h5 h6 _x19
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c1271 h h14 h15 _x10 h9 h16 h13 t _x19)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c1269 h h14 h15 _x10 h9 h16 h13 _x19 t)
  exact c662 h h5 h3 h6 h18 h17 h12
theorem c17391 (_x41 : p true 4 6) (_x10 : ¬ p false 1 5) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c17386 h t _x41 _x42 _x35 _x39 _x32 _x23 _x29 _x36 h2 _x31)
  have h4 : ¬ p true 2 3 := fun t => c791 h _x32 _x29 t h3 h2 _x42
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c17387 h t h3 _x41 _x42 _x35 h0 _x32 _x29 _x36 h2 _x31)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c17390 h t h6 h5 h3 _x41 _x10 _x42 _x35 _x39 _x23 _x29 _x36 _x19)
  have h8 : ¬ p true 3 5 := fun t => c545 h h7 h6 _x32 _x41 h2 t
  have h9 : ¬ p true 0 6 := fun t => c555 h t h7 _x29 _x31 h2 _x41
  have h10 : ¬ p true 0 4 := fun t => c561 h t h7 _x29 _x32 _x42 h2
  have h11 : ¬ p true 3 4 := fun t => c549 h h7 h6 _x32 _x42 h2 t
  exact c987 h _x23 h10 h1 h9 h4 h11 h8 _x39
theorem c17392 (_x27 : ¬ p true 0 6) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h7 : ¬ p false 0 1 := fun t => c266 h h3 t h0 _x14 h4 _x18
  have h8 : ¬ p false 1 3 := fun t => c374 h h3 h2 _x14 h0 t _x18
  have h9 : ¬ p false 3 4 := fun t => c646 h h3 _x2 _x14 h4 t _x20
  have h10 : ¬ p false 1 6 := fun t => c364 h h3 h6 h4 _x14 h0 t
  have h11 : ¬ p false 0 4 := fun t => c692 h t h6 h4 _x14 _x15 _x20
  exact c1271 h h7 h8 _x10 h10 h11 h5 h9 _x19
theorem c17393 (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p true 3 4 := fun t => c503 h _x27 h2 _x29 t _x40 _x42
  have h5 : ¬ p true 3 5 := fun t => c605 h _x27 h3 _x40 t _x29 _x32
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  exact c662 h h1 _x2 _x15 _x20 h6 h7
theorem c17394 (_x10 : ¬ p false 1 5) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 4 6 := fun t => c17391 h t _x10 _x42 _x35 _x39 _x32 _x23 _x29 _x36 _x19 _x31
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c17392 h t h9 _x10 h1 h2 h3 _x29 h6 _x19)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c17393 h t h10 h9 _x42 _x32 h3 _x29 h6 h7)
  have h12 : ¬ p false 3 5 := fun t => c270 h h5 h11 h0 h6 h2 t
  have h13 : ¬ p false 1 4 := fun t => c402 h h5 h11 t h9 h6 h1
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13058 h h13 t _x29 h12)
  have h16 : ¬ p true 0 3 := fun t => c551 h h10 t _x29 h14 h7 _x42
  have h17 : ¬ p false 0 3 := fun t => c702 h h5 t h2 h9 h15 h1
  exact c3 h h17 h16
theorem c17395 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c17394 h t _x42 _x35 _x39 _x32 _x23 _x29 _x36 _x19 _x31)
  have h8 : ¬ p false 0 3 := fun t => c368 h h4 t h2 h5 h0 h7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h8 t _x29)
  have h11 : ¬ p true 3 4 := fun t => c567 h h10 h9 t h6 _x31 _x32
  have h12 : ¬ p true 1 4 := fun t => c551 h h10 h9 _x29 t h6 _x42
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  exact c840 h h7 h14 h13 h2 h5 h1
theorem c17396 (_x10 : p false 1 5) (_x27 : p true 0 6) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 3 := fun t => c368 h h2 t _x18 _x15 h0 _x10
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 3 4 := fun t => c567 h _x27 h4 t _x40 _x31 _x32
  have h6 : ¬ p true 4 6 := fun t => c555 h _x27 h4 _x29 _x31 _x40 t
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h9 : ¬ p false 3 5 := fun t => c662 h h2 _x2 _x15 h8 h7 t
  exact c9142 h h2 h0 h9 _x14 _x10 h8 _x29
theorem c17397 (_x24 : p true 0 3) (_x27 : p true 0 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 3 4 := fun t => c567 h _x27 _x24 t _x40 _x31 _x32
  have h4 : ¬ p true 4 6 := fun t => c555 h _x27 _x24 _x29 _x31 _x40 t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : ¬ p false 3 5 := fun t => c662 h h2 _x2 _x15 h6 h5 t
  have h8 : ¬ p false 2 4 := fun t => c636 h h2 _x2 t h5 _x18 _x21
  have h9 : ¬ p false 1 4 := fun t => c774 h t h0 _x14 _x21 _x18 h5
  exact c13058 h h9 h8 _x29 h7
theorem c17398 (_x16 : p false 3 4) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c366 h _x5 _x3 _x18 t h0 _x14
  have h2 : ¬ p false 0 1 := fun t => c268 h _x3 t h0 _x14 _x21 _x18
  have h3 : ¬ p false 1 3 := fun t => c312 h _x5 _x2 h0 t _x18 _x21
  have h4 : ¬ p false 0 4 := fun t => c720 h _x5 t _x16 _x18 _x15 _x14
  have h5 : ¬ p false 4 6 := fun t => c662 h _x5 _x2 _x15 t _x16 _x17
  have h6 : ¬ p false 2 4 := fun t => c684 h _x5 _x3 _x16 t _x15 _x21
  exact c1269 h h2 h3 _x10 h1 h4 h6 _x19 h5
theorem c17399 (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c268 h _x3 t h0 _x14 _x21 _x18
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c1267 h h1 _x8 _x10 _x11 t _x16 _x19 _x20)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c1268 h h1 _x8 _x10 _x11 t _x16 _x19 _x20)
  exact c704 h h3 _x3 _x18 _x21 _x14 h2
theorem c17400 (_x27 : p true 0 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 3 := fun t => c312 h h2 _x2 h0 t _x18 _x21
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 1 5 := fun t => c17396 h t _x27 _x14 _x18 _x32 _x2 _x29 _x15 h4 _x31
  have h6 : ¬ p true 0 3 := fun t => c17397 h t _x27 _x21 _x14 _x18 _x32 _x2 _x29 _x15 h4 _x31
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c268 h h7 t h0 _x14 _x21 _x18
  have h9 : ¬ p false 1 6 := fun t => c366 h h2 h7 _x18 t h0 _x14
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h11 : ¬ p true 3 5 := fun t => c605 h _x27 h10 h4 t _x29 _x32
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c17398 h t h12 h7 h5 _x21 _x14 _x18 _x2 h2 _x15 _x19
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c17399 h t h13 h9 h7 h5 h3 _x21 _x14 _x18 _x19)
  have h15 : ¬ p false 2 4 := fun t => c702 h h2 h7 _x18 h14 t _x14
  have h16 : ¬ p false 0 4 := fun t => c692 h t h7 h12 _x14 _x15 h14
  exact c1271 h h8 h3 h5 h9 h16 h15 h13 _x19
theorem c17401 (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : ¬ p true 5 6 := fun t => c17395 h t _x35 _x39 _x32 _x23 _x29 _x36 _x19 _x31
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c312 h h4 h2 h0 t h1 h8
  have h10 : ¬ p true 0 6 := fun t => c17400 h t h8 h6 h1 _x32 h2 _x29 h5 _x19 _x31
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h10 _x29)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t h10 _x29
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h10 _x29)
  have h15 : ¬ p false 0 1 := fun t => c266 h h11 t h0 h6 h12 h1
  have h16 : ¬ p false 1 5 := fun t => c314 h h11 h2 h0 t h12 h1
  have h17 : ¬ p false 1 6 := fun t => c364 h h11 h14 h12 h6 h0 t
  have h18 : ¬ p false 3 4 := fun t => c17398 h t h12 h14 h16 h8 h6 h1 h2 h4 h5 _x19
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c1267 h h15 h9 h16 h17 h13 h18 _x19 t)
  exact c17392 h h10 h19 h16 h6 h1 h2 _x29 h5 _x19
theorem c17403 (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x8 : ¬ p false 1 3) (_x10 : ¬ p false 1 5) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c1271 h _x1 _x8 _x10 _x11 t _x13 _x16 _x19)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1267 h _x1 _x8 _x10 _x11 _x13 _x16 _x19 t)
  exact c628 h h0 _x2 _x12 _x17 _x21 h1
theorem c17404 (_x27 : ¬ p true 0 6) (_x35 : p true 2 5) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h9 : ¬ p false 1 5 := fun t => c314 h h4 _x2 h0 t h5 _x18
  have h10 : ¬ p false 1 3 := fun t => c378 h h4 h2 h5 t h0 _x15
  have h11 : ¬ p false 0 1 := fun t => c270 h h2 t h0 _x15 _x18 h5
  have h12 : ¬ p false 1 6 := fun t => c318 h h2 _x2 h0 t _x18 h5
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h11)
  have h15 : ¬ p true 5 6 := fun t => c427 h h14 h13 _x32 t _x35 h6
  have h16 : ¬ p true 2 3 := fun t => c37 h h14 h13 _x29 t _x35 h3
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c17403 h t h18 h17 h12 h11 h10 h9 h7 h5 _x2 _x19)
  have h20 : ¬ p false 4 6 := fun t => c662 h h2 _x2 _x15 t h19 h5
  have h21 : ¬ p false 0 4 := fun t => c716 h h2 t h19 h18 _x15 h17
  exact c7507 h h10 h11 h21 h20 h18 h8 h9 h2 _x19 h17 h7
theorem c17405 (_x17 : p false 3 5) (_x16 : p false 3 4) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 0 1 := fun t => c270 h h4 t h0 h5 h1 _x17
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16791 h _x17 _x27 t h6)
  have h8 : ¬ p false 4 6 := fun t => c662 h h4 h2 h5 t _x16 _x17
  have h9 : ¬ p true 3 5 := fun t => c605 h _x27 h7 _x40 t _x29 _x32
  have h10 : ¬ p true 1 2 := fun t => c485 h _x27 h7 _x40 _x35 t _x32
  have h11 : ¬ p true 2 4 := fun t => c479 h _x27 h7 t _x35 _x31 _x32
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : ¬ p true 0 3 := fun t => c555 h _x27 t _x29 _x31 _x40 h12
  have h15 : ¬ p false 5 6 := fun t => c636 h h4 h2 h13 _x16 h1 t
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c1453 h _x23 h10 h11 _x36 h14 t h9 _x39)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  exact c595 h _x27 h7 h16 _x29 _x31 h17
theorem c17406 (_x16 : p false 3 4) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 3 5 := fun t => c17405 h t _x16 _x27 _x35 _x39 _x32 _x23 _x29 _x36 _x40 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 h4 _x29 _x32
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h5 t)
  exact c150 h h6 h7 h0 h2 h1 _x16
theorem c17407 (_x25 : ¬ p true 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  exact c4881 h h0 _x3 h1 _x2
theorem c17408 (_x39 : ¬ p true 3 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c17401 h t _x39 _x32 _x23 _x29 _x36 _x19 _x31)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c17404 h t h7 h6 _x32 h1 _x29 h4 _x19)
  have h9 : ¬ p false 3 4 := fun t => c17406 h t h8 h7 _x39 _x32 _x23 _x29 _x36 h5 _x31
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c567 h h8 t h10 h5 _x31 _x32
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c368 h h3 h12 h6 h4 h0 t
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h12 h1)
  have h15 : ¬ p true 3 5 := fun t => c605 h h8 h14 h5 t _x29 _x32
  have h16 : ¬ p true 2 4 := fun t => c479 h h8 h14 t h7 _x31 _x32
  have h17 : ¬ p true 5 6 := fun t => c595 h h8 h14 h10 _x29 _x31 t
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : ¬ p false 0 1 := fun t => c270 h h3 t h0 h4 h6 h18
  have h22 : ¬ p false 1 6 := fun t => c318 h h3 h1 h0 t h6 h18
  have h23 : ¬ p false 0 4 := fun t => c696 h t h12 h18 h20 h4 h19
  have h24 : ¬ p false 4 6 := fun t => c642 h h3 h1 h19 t h6 h18
  have h25 : ¬ p false 1 3 := fun t => c312 h h3 h1 h0 t h6 h20
  exact c1268 h h21 h25 h13 h22 h23 h9 _x19 h24
theorem c17409 (_x27 : p true 0 6) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 0 4 := fun t => c603 h _x27 t h3 _x31 _x29 _x39
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h4 t)
  have h7 : ¬ p false 0 3 := fun t => c17407 h h4 t _x2
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 3 4 := fun t => c567 h _x27 h8 t h3 _x31 _x32
  have h10 : ¬ p true 4 6 := fun t => c555 h _x27 h8 _x29 _x31 h3 t
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : ¬ p false 3 6 := fun t => c150 h h5 h6 h0 _x15 t h11
  have h14 : ¬ p false 1 5 := fun t => c488 h h2 h5 h12 _x15 h0 t
  have h15 : ¬ p false 3 5 := fun t => c662 h h2 _x2 _x15 h12 h11 t
  have h16 : ¬ p false 1 3 := fun t => c160 h _x2 h6 t h11 h12 _x15
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h15 t _x29)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c13061 h _x39 h10 _x29 t h15)
  have h19 : ¬ p false 2 3 := fun t => c142 h h17 h6 h0 t h11 h12
  have h20 : ¬ p false 2 5 := fun t => c494 h h17 h2 t h0 h18 h12
  have h21 : ¬ p false 5 6 := fun t => c432 h h2 _x2 h0 h18 h12 t
  exact c1677 h h7 h16 h19 h13 h14 h20 _x19 h21
theorem c17410 (_x42 : p true 5 6) (_x25 : p true 0 4) (_x27 : ¬ p true 0 6) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 3 := fun t => c581 h _x25 t _x39 _x32 _x31 _x40
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 2 3 := fun t => c859 h _x32 _x31 _x40 h2 t _x39
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p true 0 1 := fun t => c513 h _x25 t _x29 _x39 _x42 _x40
  have h9 : ¬ p true 1 2 := fun t => c761 h _x29 t h2 _x40 _x42 _x39
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c949 h h8 h1 h6 _x27 h9 h3 t _x36)
  have h11 : ¬ p true 1 4 := fun t => c825 h t _x29 _x39 _x42 h10 h2
  have h12 : ¬ p true 3 4 := fun t => c853 h _x32 _x31 h10 h2 t _x39
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  exact c242 h h5 h4 h14 h13 h0 h7
theorem c17411 (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c17408 h t _x32 _x23 _x29 _x36 _x19 _x31)
  have h7 : ¬ p true 0 6 := fun t => c17409 h t h6 _x32 h1 _x29 h4 _x19 _x31
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h7 _x29)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h7 _x29)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t h7 _x29
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h7 _x29)
  have h13 : ¬ p false 1 3 := fun t => c378 h h8 h3 h9 t h0 h4
  have h14 : ¬ p false 1 5 := fun t => c362 h h8 h12 h9 t h0 h4
  have h15 : ¬ p true 2 3 := fun t => c859 h _x32 _x31 h5 h10 t h6
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h12 h1)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : ¬ p false 1 6 := fun t => c380 h h8 h3 h9 h17 h0 t
  have h19 : ¬ p true 5 6 := fun t => c17410 h t h16 h7 h6 _x32 _x29 _x36 h5 _x31
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 0 1 := fun t => c262 h h8 t h0 h17 h9 h20
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c17403 h t h17 h20 h18 h21 h13 h14 h11 h9 h1 _x19)
  have h23 : ¬ p false 4 6 := fun t => c624 h h3 h1 h17 h22 t h20
  have h24 : ¬ p false 0 4 := fun t => c666 h t h1 h4 h20 h9 h22
  exact c7507 h h13 h21 h24 h23 h17 h12 h14 h3 _x19 h20 h11
theorem c17412 (_x27 : ¬ p true 0 6) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h7 : ¬ p false 1 3 := fun t => c378 h h3 h2 h4 t h0 _x15
  have h8 : ¬ p false 1 5 := fun t => c362 h h3 h6 h4 t h0 _x15
  have h9 : ¬ p false 2 3 := fun t => c380 h h3 h2 h4 t h0 _x11
  have h10 : ¬ p false 5 6 := fun t => c320 h h6 _x2 h0 _x11 t h4
  have h11 : ¬ p false 3 6 := fun t => c318 h h2 _x2 h0 _x11 t h4
  have h12 : ¬ p false 2 5 := fun t => c364 h h3 h6 h4 t h0 _x11
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c1662 h h7 h9 t h11 h8 h12 _x19 h10)
  have h17 : ¬ p true 1 4 := fun t => c829 h _x31 t h5 h13 h15 h14
  have h18 : ¬ p false 1 4 := fun t => c242 h h3 h6 h16 t h0 _x15
  exact c9 h h18 h17
theorem c17413 (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x29 : p true 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 1 4 := fun t => c242 h h1 _x3 _x16 t h0 _x15
  have h3 : ¬ p false 2 4 := fun t => c244 h h1 _x3 _x16 t h0 _x11
  exact c13058 h h2 h3 _x29 _x17
theorem c17414 (_x3 : p false 0 3) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 h1)
  have h5 : ¬ p true 3 6 := fun t => c603 h _x27 h4 _x40 _x31 _x29 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c318 h h3 h1 h0 _x11 h6 t
  have h8 : ¬ p false 2 5 := fun t => c366 h h3 _x3 h6 _x11 h0 t
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : ¬ p false 3 4 := fun t => c17413 h t h7 _x3 _x11 _x29 _x15
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c595 h _x27 h4 h12 _x29 _x31 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c356 h h3 _x3 t h0 _x11 h14
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c37 h h4 t _x29 h16 h10 _x40
  exact c6382 h h17 _x3 _x40 h8 h16 _x23 h9 _x27 _x29
theorem c17415 (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 4 6 := fun t => c555 h _x27 _x24 _x29 _x31 _x40 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c432 h h6 h4 h0 t h3 _x21
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13058 h h7 t _x29 _x17)
  have h10 : ¬ p true 1 2 := fun t => c7932 h t _x29 h7 _x17
  have h11 : ¬ p true 5 6 := fun t => c551 h _x27 _x24 _x29 h8 _x40 t
  have h12 : ¬ p false 0 1 := fun t => c384 h h6 t h0 h9 h3 _x21
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c6494 h h10 t h11 _x32 _x39 h2 h8 _x24 h13 _x23 h1)
  have h16 : ¬ p true 2 5 := fun t => c37 h h14 h13 _x29 h15 t _x40
  have h17 : ¬ p true 2 4 := fun t => c63 h h14 h13 _x31 h1 h15 t
  exact c1597 h _x23 h10 h17 h16 _x32 _x39 h2 h11
theorem c17416 (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 0 3 := fun t => c17414 h t _x27 h1 _x23 _x29 h0 _x40 _x31
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 4 6 := fun t => c555 h _x27 h3 _x29 _x31 _x40 t
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : ¬ p false 5 6 := fun t => c17415 h t _x39 _x17 h3 _x27 _x32 _x23 _x29 _x40 _x31
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c503 h _x27 t _x29 _x37 _x40 h7
  have h9 : ¬ p true 0 4 := fun t => c595 h _x27 t _x37 _x29 _x31 h7
  exact c1151 h h8 _x23 h9 h5 _x32 _x36 _x39 h4
theorem c17417 (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c250 h _x6 _x4 _x9 h0 t _x18
  have h2 : ¬ p false 1 3 := fun t => c222 h _x4 _x2 _x15 _x18 t _x9
  exact c2185 h h2 h1 _x3 _x19 _x21 _x11 _x14 h0 _x10 _x4 _x2
theorem c17418 (_x17 : ¬ p false 3 5) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 0 3 := fun t => c17414 h t _x27 h2 _x23 _x29 h1 _x40 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c555 h _x27 h4 _x29 _x31 _x40 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c17416 h t _x17 _x37 _x27 _x32 _x23 _x29 _x36 _x40 _x31)
  have h12 : ¬ p true 0 4 := fun t => c603 h _x27 t _x40 _x31 _x29 h11
  have h13 : ¬ p true 0 1 := fun t => c531 h _x27 t _x31 _x40 _x37 h11
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c13061 h h11 h5 _x29 t _x17)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h12 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c1149 h h13 _x23 h12 h8 _x32 _x36 h5 t)
  have h18 : ¬ p false 2 5 := fun t => c494 h h10 h9 t h0 h14 h6
  have h19 : ¬ p false 1 5 := fun t => c462 h h9 h7 h1 h6 h14 t
  have h20 : ¬ p false 2 4 := fun t => c2195 h h16 h2 h1 h18 h0 h19 t h15 h10 h7 h14
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  exact c683 h _x27 h4 _x37 h22 h21 h17
theorem c17419 (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 1 6 := fun t => c17411 h t _x23 _x29 _x36 _x19 _x31
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c17412 h t h5 h3 _x29 h2 _x19 _x31)
  have h7 : ¬ p false 0 3 := fun t => c17414 h t h6 h5 _x23 _x29 h2 h1 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c555 h h6 h8 _x29 _x31 h1 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17418 h t _x37 h6 h4 _x23 _x29 _x36 h1 _x31)
  have h14 : ¬ p false 3 6 := fun t => c318 h h12 h3 h0 h5 t h13
  have h15 : ¬ p false 1 3 := fun t => c338 h h12 h3 h2 h5 t h13
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 0 4 := fun t => c603 h h6 t h1 _x31 _x29 h16
  have h18 : ¬ p true 0 1 := fun t => c531 h h6 t _x31 h1 _x37 h16
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c1149 h h18 _x23 h17 h11 h4 _x36 h9 t)
  have h21 : ¬ p false 2 3 := fun t => c726 h h12 h19 h10 h2 t h13
  have h22 : ¬ p false 1 5 := fun t => c488 h h12 h19 h10 h2 h0 t
  have h23 : ¬ p true 1 4 := fun t => c551 h h6 h8 _x29 t h1 h20
  have h24 : ¬ p false 1 4 := fun t => c13329 h h21 h22 h15 h14 _x19 h5 t h2 h7 h19
  exact c9 h h24 h23
theorem c17420 (_x39 : p true 3 6) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c17412 h t _x11 _x2 _x29 _x15 _x19 _x31)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 4 6 := fun t => c555 h h2 h3 _x29 _x31 h1 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c662 h h7 _x2 _x15 h5 _x16 t
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h8 t _x29)
  have h10 : ¬ p false 1 3 := fun t => c190 h h9 _x2 h0 t _x16 h5
  have h11 : ¬ p true 0 4 := fun t => c603 h h2 t h1 _x31 _x29 _x39
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c13061 h _x39 h4 _x29 t h8)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : ¬ p false 3 6 := fun t => c194 h h9 _x2 h0 h12 _x16 t
  have h15 : ¬ p false 2 3 := fun t => c206 h h9 _x2 t _x16 h12 _x11
  have h16 : ¬ p false 1 5 := fun t => c462 h h7 _x2 _x15 h5 h12 t
  exact c13329 h h15 h16 h10 h14 _x19 _x11 h12 _x15 _x3 h13
theorem c17421 (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h6 : ¬ p true 1 6 := fun t => c17411 h t _x23 _x29 _x36 _x19 _x31
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c17412 h t h7 h5 _x29 h3 _x19 _x31)
  have h9 : ¬ p false 0 3 := fun t => c17414 h t h8 h7 _x23 _x29 h3 h4 _x31
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c555 h h8 h10 _x29 _x31 h4 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 3 4 := fun t => c17419 h t _x23 _x29 _x36 _x19 _x31
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 3 5 := fun t => c662 h h2 h5 h3 h12 h14 t
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h15 t _x29)
  have h17 : ¬ p true 3 6 := fun t => c17420 h t h14 h9 h7 h5 _x29 h3 _x19 _x31
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c17415 h t h17 h15 h10 h8 h6 _x23 _x29 h4 _x31
  have h20 : ¬ p false 1 4 := fun t => c194 h h16 h5 h0 t h14 h18
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  exact c551 h h8 h10 _x29 h22 h4 h21
theorem c17422 (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c85 h t _x23 h5 _x29 _x31 _x40
  have h7 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 h5 _x29 _x31 t
  have h8 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h5 h3 _x40 t
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h12 : ¬ p false 1 4 := fun t => c432 h h2 _x2 h0 t h11 h10
  have h13 : ¬ p false 2 4 := fun t => c476 h h2 h9 t h0 _x11 h10
  exact c13058 h h12 h13 _x29 _x17
theorem c17423 (_x11 : p false 1 6) (_x2 : p false 0 2) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c17412 h t _x11 _x2 _x29 _x15 _x19 _x31)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17422 h t h4 _x11 _x2 _x23 _x29 h3 _x31)
  have h6 : ¬ p false 3 6 := fun t => c318 h h2 _x2 h0 _x11 t h5
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c603 h h4 t h3 _x31 _x29 h7
  have h9 : ¬ p true 2 5 := fun t => c331 h h4 _x23 t _x31 _x29 h7
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h11 : ¬ p false 0 3 := fun t => c17407 h h8 t _x2
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : ¬ p false 4 6 := fun t => c486 h h2 h10 t _x11 h0 h12
  have h15 : ¬ p true 4 6 := fun t => c555 h h4 h13 _x29 _x31 h3 t
  exact c20 h h14 h15
theorem c17424 (_x27 : p true 0 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c17421 h t _x29 _x36 _x19 _x31)
  have h3 : ¬ p false 1 6 := fun t => c17423 h t _x2 h2 _x29 h1 _x19 _x31
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 3 6 := fun t => c17409 h _x27 t h4 _x2 _x29 h1 _x19 _x31
  have h9 : ¬ p true 2 4 := fun t => c447 h _x27 h2 t h7 _x31 h4
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : ¬ p false 0 1 := fun t => c270 h h6 t h0 h1 h10 _x17
  have h13 : ¬ p false 4 6 := fun t => c642 h h6 _x2 h11 t h10 _x17
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h17 : ¬ p true 2 5 := fun t => c425 h h2 h14 h4 h16 h7 t
  have h18 : ¬ p true 3 5 := fun t => c605 h _x27 h15 h7 t _x29 h4
  have h19 : ¬ p true 0 3 := fun t => c555 h _x27 t _x29 _x31 h7 h16
  have h20 : ¬ p true 1 2 := fun t => c435 h _x27 h2 t _x31 h7 h16
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c1438 h h20 h9 h17 _x36 h19 t h18 h8)
  have h23 : ¬ p false 5 6 := fun t => c17400 h _x27 t h21 h10 h4 _x2 _x29 h1 _x19 _x31
  have h24 : ¬ p true 5 6 := fun t => c503 h _x27 h14 _x29 h22 h7 t
  exact c21 h h23 h24
theorem c17425 (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c270 h _x5 t h0 _x15 _x18 _x17
  have h2 : ¬ p false 0 4 := fun t => c17389 h t _x8 h1 _x13 _x11 _x12 _x10 _x14 _x18 _x5 _x15 _x19
  exact c1269 h h1 _x8 _x10 _x11 h2 _x13 _x19 _x20
theorem c17426 (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 0 1 := fun t => c165 h _x23 t _x29 _x39 _x41 h0
  have h3 : ¬ p true 1 2 := fun t => c193 h _x25 _x23 t _x29 _x39 _x41
  exact c949 h h2 _x24 h1 _x27 h3 _x33 _x35 _x36
theorem c17427 (_x41 : p true 4 6) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c17421 h t _x29 _x36 _x19 _x31)
  have h3 : ¬ p true 0 6 := fun t => c17424 h t _x17 _x2 _x29 _x36 _x19 _x31
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h3 _x29)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h4 _x2)
  have h6 : ¬ p true 2 3 := fun t => c85 h h5 h2 t _x29 _x31 h1
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h3 _x29)
  have h9 : ¬ p true 0 3 := fun t => c97 h t h2 h8 h1 _x31 _x29
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h12 : ¬ p false 1 5 := fun t => c362 h h11 h4 _x17 t h0 h10
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c378 h h11 h14 _x17 t h0 h10
  have h16 : ¬ p false 2 4 := fun t => c11192 h t h3 _x29
  have h17 : ¬ p false 1 6 := fun t => c17423 h t _x2 h2 _x29 h10 _x19 _x31
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c453 h h5 h2 t _x31 h18 _x41
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p true 3 6 := fun t => c17426 h t h19 _x41 h6 h5 h9 h3 h2 _x29 _x36
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : ¬ p false 4 6 := fun t => c17392 h h3 t h12 h20 h22 _x2 _x29 h10 _x19
  exact c17425 h h22 h23 h20 h7 h12 h15 h16 _x17 h17 h14 h10 _x19
theorem c17428 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c17421 h t _x29 _x36 _x19 _x31)
  have h3 : ¬ p false 1 6 := fun t => c17423 h t _x2 h2 _x29 h1 _x19 _x31
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 0 6 := fun t => c17424 h t _x17 _x2 _x29 _x36 _x19 _x31
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t h8 _x29
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h8 _x29)
  have h12 : ¬ p false 1 3 := fun t => c378 h h9 h6 _x17 t h0 h1
  have h13 : ¬ p false 1 5 := fun t => c362 h h9 h11 _x17 t h0 h1
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h11 _x2)
  have h15 : ¬ p true 2 3 := fun t => c85 h h14 h2 t _x29 _x31 h7
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p true 4 6 := fun t => c17427 h t _x17 _x2 _x29 _x36 _x19 _x31
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c662 h h6 _x2 h1 h18 t _x17
  have h20 : ¬ p false 0 4 := fun t => c726 h h6 t h18 h1 h16 _x17
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1271 h t h12 h13 h3 h20 h10 h19 _x19)
  have h22 : ¬ p false 3 6 := fun t => c270 h h6 h21 h0 h1 t _x17
  have h23 : ¬ p false 5 6 := fun t => c272 h h11 h21 h0 h1 t _x17
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  exact c17410 h h25 h14 h8 h24 h4 _x29 _x36 h7 _x31
theorem c17429 (_x2 : p false 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c17421 h t _x29 _x36 _x19 _x31)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 1 6 := fun t => c17423 h t _x2 h0 _x29 h1 _x19 _x31
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c17428 h t _x2 _x29 _x36 _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h4 t _x29)
  have h7 : ¬ p true 2 3 := fun t => c327 h h6 h0 t h5 _x31 h3
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 h0
  exact c12 h h8 h7
theorem c17430 (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c11418 h _x17 t _x29)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c327 h h4 _x23 h6 h3 _x31 t
  have h8 : ¬ p true 0 4 := fun t => c85 h t _x23 h6 _x29 _x31 _x40
  have h9 : ¬ p true 5 6 := fun t => c323 h h4 _x23 h6 _x29 _x31 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h13 : ¬ p false 1 4 := fun t => c468 h h2 h11 t h0 _x15 h12
  have h14 : ¬ p false 2 4 := fun t => c476 h h2 h11 t h0 h10 h12
  exact c13058 h h13 h14 _x29 _x17
theorem c17431 (_x33 : p true 2 3) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17430 h t _x23 _x29 _x15 _x40 _x31)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 0 4 := fun t => c85 h t _x23 _x33 _x29 _x31 _x40
  have h5 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 _x33 _x29 _x31 t
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h4 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h9 : ¬ p false 3 6 := fun t => c270 h h3 h7 h0 _x15 t h1
  have h10 : ¬ p false 0 3 := fun t => c272 h t h7 h0 _x15 h8 h1
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : ¬ p true 2 5 := fun t => c331 h _x27 _x23 t _x31 _x29 h11
  have h14 : ¬ p true 4 6 := fun t => c555 h _x27 h12 _x29 _x31 _x40 t
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  exact c388 h h6 h7 h0 h15 h8 h16
theorem c17432 (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 2 3 := fun t => c17431 h t _x27 _x23 _x29 h1 _x40 _x31
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17430 h t _x23 _x29 h1 _x40 _x31)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h9 : ¬ p false 4 6 := fun t => c726 h h6 h7 t h1 h3 h4
  have h10 : ¬ p false 1 4 := fun t => c130 h h6 h7 t h0 h3 h4
  have h11 : ¬ p false 3 6 := fun t => c270 h h6 h8 h0 h1 t h4
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h15 : ¬ p true 0 3 := fun t => c555 h _x27 t _x29 _x31 _x40 h12
  have h16 : ¬ p true 2 5 := fun t => c451 h _x27 _x23 t _x31 h13 h12
  have h17 : ¬ p true 2 4 := fun t => c211 h _x27 _x23 t h13 _x29 h14
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c957 h t h15 _x25 h5 h2 h17 h16 _x36)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h20 : ¬ p true 3 4 := fun t => c531 h _x27 h18 _x31 _x40 t h14
  have h21 : ¬ p false 3 4 := fun t => c30 h h7 h8 h0 h19 h4 t
  exact c16 h h21 h20
theorem c17433 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 3 := fun t => c17431 h t _x27 _x23 _x29 _x15 _x40 _x31
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17430 h t _x23 _x29 _x15 _x40 _x31)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c726 h h5 _x4 t _x15 h2 h3
  have h7 : ¬ p false 1 4 := fun t => c130 h h5 _x4 t h0 h2 h3
  have h8 : ¬ p false 2 4 := fun t => c712 h h5 _x4 t _x15 _x18 h3
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h12 : ¬ p true 0 3 := fun t => c555 h _x27 t _x29 _x31 _x40 h9
  have h13 : ¬ p true 2 5 := fun t => c451 h _x27 _x23 t _x31 h10 h9
  have h14 : ¬ p true 1 6 := fun t => c447 h _x27 _x23 h11 _x40 _x31 t
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  exact c366 h h5 h15 _x18 h17 h0 h16
theorem c17434 (_x35 : ¬ p true 2 5) (_x20 : ¬ p false 4 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c17421 h t _x29 _x36 _x19 _x31)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17432 h t _x27 h2 _x29 _x36 h1 _x31)
  have h4 : ¬ p true 3 6 := fun t => c603 h _x27 h3 h1 _x31 _x29 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p true 0 3 := fun t => c555 h _x27 t _x29 _x31 h1 _x41
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c368 h h7 h10 h5 h8 h0 t
  have h12 : ¬ p true 1 2 := fun t => c435 h _x27 h2 t _x31 h1 _x41
  have h13 : ¬ p false 0 4 := fun t => c17433 h t h5 _x27 h2 _x29 h8 h1 _x31
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17430 h t h2 _x29 h8 h1 _x31)
  have h15 : ¬ p false 0 1 := fun t => c270 h h7 t h0 h8 h5 h14
  have h16 : ¬ p true 2 3 := fun t => c17431 h t _x27 h2 _x29 h8 h1 _x31
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p true 3 5 := fun t => c5792 h h17 _x29 t h2
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h20 : ¬ p false 1 6 := fun t => c366 h h7 h10 h5 t h0 h19
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 2 4 := fun t => c447 h _x27 h2 t h1 _x31 h21
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c1438 h h12 h22 _x35 _x36 h9 t h18 h4)
  have h25 : ¬ p true 5 6 := fun t => c595 h _x27 h3 h24 _x29 _x31 t
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h25)
  have h27 : ¬ p false 1 3 := fun t => c348 h h7 h10 t h0 h8 h26
  have h28 : ¬ p false 3 4 := fun t => c684 h h7 h10 t h23 h8 h26
  exact c1268 h h15 h27 h11 h20 h13 h28 _x19 _x20
theorem c17435 (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c380 h t _x5 _x17 _x12 h0 _x11
  have h2 : ¬ p false 2 5 := fun t => c366 h _x5 _x3 _x18 _x11 h0 t
  have h3 : ¬ p false 5 6 := fun t => c356 h _x5 _x3 _x12 h0 _x11 t
  exact c1074 h _x1 _x2 _x4 h1 _x10 h2 _x19 h3
theorem c17436 (_x41 : p true 4 6) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c17421 h t _x29 _x36 _x19 _x31)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c17432 h t _x27 h3 _x29 _x36 h1 _x31)
  have h5 : ¬ p true 3 6 := fun t => c603 h _x27 h4 h1 _x31 _x29 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c17433 h t h6 _x27 h3 _x29 h2 h1 _x31
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17430 h t h3 _x29 h2 h1 _x31)
  have h11 : ¬ p false 0 1 := fun t => c270 h h9 t h0 h2 h6 h10
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c17431 h t _x27 h3 _x29 h2 h1 _x31
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c17429 h t _x29 _x36 _x19 _x31
  have h16 : ¬ p true 0 3 := fun t => c555 h _x27 t _x29 _x31 h1 _x41
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c368 h h9 h17 h6 h2 h0 t
  have h19 : ¬ p false 1 6 := fun t => c17435 h t h18 h17 h7 h11 h6 h14 h10 h15 h9 _x19
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : ¬ p true 2 4 := fun t => c447 h _x27 h3 t h1 _x31 h20
  have h22 : ¬ p true 2 5 := fun t => c425 h h3 h12 h20 _x41 h1 t
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c17434 h h22 t _x41 _x27 _x29 _x36 _x19 _x31)
  exact c702 h h9 h17 h6 h25 h23 h24
theorem c17437 (_x3 : p false 0 3) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x23 : p true 0 2) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c270 h _x5 t h0 _x15 _x18 _x17
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 1 5 := fun t => c368 h _x5 _x3 _x18 _x15 h0 t
  have h4 : ¬ p false 1 6 := fun t => c17435 h t h3 _x3 _x4 h1 _x18 _x12 _x17 _x2 _x5 _x19
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c447 h _x27 _x23 t h2 _x31 h5
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c702 h _x5 _x3 _x18 _x20 h7 t
  have h9 : ¬ p false 5 6 := fun t => c672 h _x5 _x3 _x12 h7 _x20 t
  have h10 : ¬ p false 0 6 := fun t => c11172 h _x18 h2 _x4 _x17 h1 _x12 h0 h7 t _x5
  exact c1074 h h1 _x2 _x4 h10 h3 h8 _x19 h9
theorem c17438 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x24 : p true 0 3) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c1074 h _x1 _x2 _x4 _x6 _x10 _x14 _x19 t)
  have h4 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 h2 h1 t _x29
  have h5 : ¬ p false 1 4 := fun t => c748 h t h0 _x12 _x17 h3 _x20
  exact c9 h h5 h4
theorem c17439 (_x27 : p true 0 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c17421 h t _x29 _x36 _x19 _x31)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17430 h t h3 _x29 h2 h1 _x31)
  have h5 : ¬ p false 0 2 := fun t => c17429 h t _x29 _x36 _x19 _x31
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c17431 h t _x27 h3 _x29 h2 h1 _x31
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c17432 h t _x27 h3 _x29 _x36 h1 _x31)
  have h11 : ¬ p true 3 6 := fun t => c603 h _x27 h10 h1 _x31 _x29 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 1 := fun t => c270 h h7 t h0 h2 h12 h4
  have h14 : ¬ p false 0 4 := fun t => c17433 h t h12 _x27 h3 _x29 h2 h1 _x31
  have h15 : ¬ p true 4 6 := fun t => c17436 h t _x27 _x29 _x36 _x19 _x31
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c17437 h t h16 h14 h12 h9 _x27 h4 h5 h3 h7 h2 _x19 _x31
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c97 h h18 h3 t h1 _x31 _x29
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : ¬ p false 0 6 := fun t => c11172 h h12 h1 h14 h4 h13 h9 h0 h20 t h7
  have h22 : ¬ p false 1 5 := fun t => c762 h t h0 h20 h16 h12 h4
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c17438 h t h22 h21 h18 h16 h14 h13 h9 h4 h5 h3 _x29 _x19)
  have h24 : ¬ p false 1 4 := fun t => c768 h t h0 h23 h4 h12 h16
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h26 : ¬ p true 5 6 := fun t => c551 h _x27 h18 _x29 h25 h1 t
  have h27 : ¬ p true 2 5 := fun t => c105 h h18 h3 t h1 h25 _x29
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h26)
  have h29 : ¬ p false 1 3 := fun t => c764 h t h0 h20 h16 h28 h4
  have h30 : p false 1 6 := Classical.byContradiction (fun t => c877 h h5 h17 h14 h21 h29 h24 h22 t)
  have h31 : ¬ p false 3 4 := fun t => c13391 h h3 h28 h2 _x31 h23 _x29 t h30 h0 h12 h4
  have h32 : p true 3 4 := Classical.byContradiction (fun t => c16 h h31 t)
  have h33 : ¬ p true 1 6 := fun t => c567 h _x27 h18 h32 h1 _x31 t
  have h34 : ¬ p true 1 2 := fun t => c81 h h18 h3 t _x31 h1 h32
  exact c1587 h h34 h8 h19 h27 h33 h11 h15 h26
theorem c17440 (_x1 : ¬ p false 0 1) (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x24 : ¬ p true 0 3) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c1269 h _x1 _x8 _x10 _x11 _x4 h3 _x19 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c1271 h _x1 _x8 _x10 _x11 _x4 h3 t _x19)
  have h9 : ¬ p true 2 5 := fun t => c11966 h h0 _x23 _x24 h1 h6 t _x27 _x29
  have h10 : ¬ p false 2 5 := fun t => c688 h h5 h2 h8 h7 _x15 t
  exact c14 h h10 h9
theorem c17441 (_x4 : ¬ p false 0 4) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c17421 h t _x29 _x36 _x19 _x31)
  have h3 : ¬ p true 0 6 := fun t => c17439 h t _x29 _x36 _x19 _x31
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h3 _x29)
  have h5 : ¬ p true 0 3 := fun t => c97 h t h2 h4 h1 _x31 _x29
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h3 _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17430 h t h2 _x29 h7 h1 _x31)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h10 : ¬ p false 1 5 := fun t => c362 h h9 h6 h8 t h0 h7
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c378 h h9 h12 h8 t h0 h7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h15 : ¬ p true 2 3 := fun t => c85 h h14 h2 t _x29 _x31 h1
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c380 h h9 h12 h8 h16 h0 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c17440 h t h17 _x4 h5 h10 h13 h3 h2 _x29 h7 _x19)
  have h20 : ¬ p false 3 6 := fun t => c270 h h12 h19 h0 h7 t h8
  have h21 : ¬ p false 5 6 := fun t => c272 h h6 h19 h0 h7 t h8
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  exact c17410 h h23 h14 h3 h22 h18 _x29 _x36 h1 _x31
theorem c17442 (_x12 : p false 2 3) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 1 2 := fun t => c761 h _x29 t h1 _x40 _x42 _x39
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17430 h t _x23 _x29 h4 _x40 _x31)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c380 h h3 h7 h5 _x12 h0 t
  have h9 : ¬ p false 4 6 := fun t => c726 h h7 _x4 t h4 _x12 h5
  have h10 : ¬ p false 1 4 := fun t => c130 h h7 _x4 t h0 _x12 h5
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : ¬ p true 2 3 := fun t => c791 h h11 _x29 t h1 _x40 _x42
  have h15 : ¬ p true 0 1 := fun t => c429 h _x23 t h11 _x42 _x40 h1
  have h16 : ¬ p true 0 4 := fun t => c17410 h _x42 t _x27 _x39 h11 _x29 _x36 _x40 _x31
  have h17 : ¬ p true 2 5 := fun t => c823 h _x31 _x29 _x39 h12 h1 t
  exact c3274 h h16 h15 _x27 _x39 h2 h14 _x36 h11 _x40 h13 h17
theorem c17443 (_x1 : p false 0 1) (_x18 : ¬ p false 3 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c17441 h t _x29 _x36 _x19 _x31)
  have h3 : ¬ p true 0 6 := fun t => c17439 h t _x29 _x36 _x19 _x31
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h3 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c17421 h t _x29 _x36 _x19 _x31)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17430 h t h7 _x29 h5 h6 _x31)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h10 : ¬ p false 1 5 := fun t => c362 h h9 h4 h8 t h0 h5
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c378 h h9 h12 h8 t h0 h5
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h3 _x29)
  have h15 : ¬ p false 5 6 := fun t => c272 h h4 _x1 h0 h5 t h8
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p false 2 3 := fun t => c17442 h t h16 h1 h2 h3 h7 _x29 _x36 h6 _x31
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c793 h _x31 _x29 h18 h14 t h16
  have h20 : ¬ p true 1 6 := fun t => c859 h t _x31 h6 h14 h18 h1
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : ¬ p false 3 4 := fun t => c542 h h12 _x1 h22 h21 t h8
  have h24 : ¬ p false 2 5 := fun t => c486 h h12 h2 h21 h22 h0 t
  exact c1662 h h13 h17 h23 _x18 h10 h24 _x19 h15
theorem c17444 (_x18 : ¬ p false 3 6) (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c17441 h t _x29 _x36 _x19 _x31)
  have h1 : ¬ p true 0 6 := fun t => c17439 h t _x29 _x36 _x19 _x31
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h1 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c17421 h t _x29 _x36 _x19 _x31)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17430 h t h5 _x29 h4 h3 _x31)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h10 : ¬ p false 0 1 := fun t => c17443 h t _x18 _x29 _x36 _x19 _x31
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h10)
  have h13 : ¬ p true 4 6 := fun t => c165 h h5 h11 _x29 h9 t h2
  have h14 : ¬ p true 2 3 := fun t => c85 h h12 h5 t _x29 _x31 h3
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  exact c726 h h8 h0 h15 h4 h16 h6
theorem c17445 (_x29 : p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c17421 h t _x29 _x36 _x19 _x31)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17430 h t h5 _x29 h1 h2 _x31)
  have h7 : ¬ p true 0 6 := fun t => c17439 h t _x29 _x36 _x19 _x31
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h7 _x29)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t h7 _x29
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h7 _x29)
  have h12 : ¬ p false 1 3 := fun t => c378 h h8 h4 h6 t h0 h1
  have h13 : ¬ p false 1 5 := fun t => c362 h h8 h11 h6 t h0 h1
  have h14 : ¬ p true 0 3 := fun t => c97 h t h5 h9 h2 _x31 _x29
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c17441 h t _x29 _x36 _x19 _x31)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c17444 h t _x29 _x36 _x19 _x31)
  have h17 : ¬ p false 0 1 := fun t => c270 h h4 t h0 h1 h16 h6
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h17)
  have h20 : ¬ p true 2 3 := fun t => c85 h h19 h5 t _x29 _x31 h2
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c380 h h8 h4 h6 h21 h0 t
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p false 2 5 := fun t => c17389 h h15 h12 h17 h10 h22 h21 h13 t h16 h4 h1 _x19
  have h25 : ¬ p true 2 5 := fun t => c11966 h h23 h5 h14 h19 h18 t h7 _x29
  exact c14 h h24 h25
theorem c17446 (_x12 : p false 2 3) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h2 : ¬ p false 2 5 := fun t => c282 h _x5 h1 _x8 _x18 _x15 t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c150 h _x4 h1 h0 _x15 _x18 t
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 3 5 := fun t => c270 h _x5 h1 h0 _x15 _x18 t
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 2 4 := fun t => c162 h _x4 h1 _x8 _x18 _x15 t
  have h9 : ¬ p false 4 6 := fun t => c144 h _x4 h1 h0 _x12 _x18 t
  have h10 : ¬ p false 5 6 := fun t => c276 h _x5 h1 _x8 _x12 _x15 t
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : ¬ p true 0 6 := fun t => c647 h t _x23 h3 h7 h5 h11
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c370 h h13 _x5 t h0 _x12 _x18
  have h15 : ¬ p false 1 4 := fun t => c252 h h13 _x4 t _x8 _x12 _x15
  exact c1762 h h15 h8 h4 h9 h14 h2 h6 h10
theorem c17447 (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x17 : ¬ p false 3 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c1762 h t _x13 _x16 _x20 _x10 _x14 _x17 _x21)
  have h6 : ¬ p true 0 3 := fun t => c645 h t _x23 h2 h1 h4 h3
  have h7 : ¬ p false 0 3 := fun t => c248 h _x4 t _x18 _x15 h0 h5
  exact c3 h h7 h6
theorem c17448 (_x21 : p false 5 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h2 : ¬ p false 2 4 := fun t => c162 h _x4 h1 _x8 _x18 _x15 t
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c270 h _x5 h1 h0 _x15 _x18 t
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c468 h _x5 _x4 t h0 _x15 _x21
  have h7 : ¬ p false 0 3 := fun t => c348 h _x5 t _x8 h0 _x15 _x21
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  exact c93 h h9 _x23 h3 h8 _x31 h5
theorem c17449 (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 _x38 _x37 _x34
  have h1 : ¬ p true 3 6 := fun t => c641 h _x24 _x23 _x34 _x40 _x42 t
  have h2 : ¬ p true 1 4 := fun t => c93 h _x24 _x23 _x34 t _x31 _x38
  have h3 : ¬ p true 1 2 := fun t => c81 h _x24 _x23 t _x31 _x40 _x37
  have h4 : ¬ p true 4 6 := fun t => c657 h _x24 _x23 _x35 _x42 t _x37
  exact c1411 h h0 h3 _x29 h2 _x27 _x36 h1 h4
theorem c17450 (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h2 : ¬ p false 2 5 := fun t => c282 h _x5 h1 _x8 _x18 _x15 t
  have h3 : ¬ p false 3 4 := fun t => c150 h _x4 h1 h0 _x15 _x18 t
  have h4 : ¬ p false 2 4 := fun t => c162 h _x4 h1 _x8 _x18 _x15 t
  have h5 : ¬ p false 3 5 := fun t => c270 h _x5 h1 h0 _x15 _x18 t
  have h6 : ¬ p false 1 5 := fun t => c368 h _x5 _x3 _x18 _x15 h0 t
  have h7 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 h0 _x15 t
  exact c17447 h _x21 h7 h6 h2 h3 h4 h5 _x18 _x4 _x23 _x15
theorem c17451 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 3 5 := fun t => c270 h _x5 h2 h0 h3 _x18 t
  have h5 : ¬ p false 2 4 := fun t => c162 h _x4 h2 h1 _x18 h3 t
  have h6 : ¬ p false 3 4 := fun t => c150 h _x4 h2 h0 h3 _x18 t
  have h7 : ¬ p false 2 5 := fun t => c282 h _x5 h2 h1 _x18 h3 t
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h12 : ¬ p false 5 6 := fun t => c17448 h t _x18 _x4 _x5 _x23 h1 h3 _x31
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c17450 h t h12 _x18 _x4 _x5 _x23 h1 h3
  have h15 : ¬ p true 0 6 := fun t => c635 h t _x23 h9 h10 h8 h13
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  exact c17449 h h16 h15 h13 h11 h10 h9 h8 _x23 _x29 _x36 _x40 _x31
theorem c17452 (_x42 : p true 5 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c639 h t _x23 _x34 _x40 _x38 _x39
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c258 h h2 _x4 t _x8 h0 _x15
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c2332 h h4 _x38 _x42 t _x40 _x39
  have h6 : ¬ p true 0 3 := fun t => c641 h t _x23 _x34 _x40 _x42 _x39
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  exact c228 h _x4 h8 _x8 h0 _x15 h7
theorem c17453 (_x34 : p true 2 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 5 6 := fun t => c17452 h t _x34 _x38 _x39 _x4 _x23 _x8 _x15 _x40
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p false 1 4 := fun t => c468 h _x5 _x4 t h0 _x15 h2
  have h4 : ¬ p false 0 3 := fun t => c348 h _x5 t _x8 h0 _x15 h2
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  exact c93 h h6 _x23 _x34 h5 _x31 _x38
theorem c17454 (_x21 : p false 5 6) (_x35 : p true 2 5) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h2 : ¬ p false 1 4 := fun t => c468 h _x5 _x4 t h0 _x15 _x21
  have h3 : ¬ p false 2 3 := fun t => c276 h _x5 h1 _x8 t _x15 _x21
  have h4 : ¬ p false 4 6 := fun t => c384 h _x5 h1 h0 _x13 t _x21
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  exact c849 h _x31 h5 h7 _x39 h6 _x35
theorem c17455 (_x41 : p true 4 6) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c451 h t _x23 _x35 _x31 _x30 _x41
  have h1 : ¬ p true 0 3 := fun t => c653 h t _x23 _x35 _x40 _x41 _x39
  have h2 : ¬ p true 0 4 := fun t => c649 h t _x23 _x35 _x38 _x39 _x41
  have h3 : ¬ p true 2 3 := fun t => c849 h _x31 _x30 _x41 _x39 t _x35
  have h4 : ¬ p true 1 2 := fun t => c769 h _x30 t _x35 _x38 _x39 _x41
  have h5 : ¬ p true 0 1 := fun t => c405 h _x23 t _x30 _x41 _x42 _x35
  exact c955 h h5 h1 h2 h0 h4 h3 _x34 _x36
theorem c17456 (_x30 : p true 1 4) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 4 6 := fun t => c17455 h t _x30 _x42 _x35 _x34 _x38 _x39 _x23 _x36 _x40 _x31
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c156 h _x4 h2 h1 t h3 h5
  have h7 : ¬ p false 0 3 := fun t => c228 h _x4 t h1 h0 h3 h5
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h10 : ¬ p true 0 1 := fun t => c297 h _x23 t _x31 _x42 _x39 h8
  have h11 : ¬ p true 0 4 := fun t => c633 h t _x23 h8 _x39 _x42 _x40
  have h12 : ¬ p true 1 6 := fun t => c843 h t _x30 _x40 _x35 h8 _x39
  have h13 : ¬ p true 1 2 := fun t => c753 h _x30 t h8 _x39 _x42 _x40
  have h14 : ¬ p true 3 4 := fun t => c101 h h9 _x23 _x35 _x31 _x30 t
  exact c1305 h h10 h13 _x29 h12 h11 _x34 h14 h4
theorem c17457 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 3 6 := fun t => c17451 h t _x4 _x5 _x23 h2 _x36 h4 _x31
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p false 5 6 := fun t => c17454 h t h8 h7 h6 _x4 _x5 h3 h1 _x31
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h3 t)
  have h12 : ¬ p false 1 5 := fun t => c488 h _x5 _x4 _x20 h1 h0 t
  have h13 : ¬ p false 2 3 := fun t => c156 h _x4 h11 h3 t h1 _x20
  have h14 : ¬ p false 0 3 := fun t => c228 h _x4 t h3 h0 h1 _x20
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c1667 h h14 h13 t h5 h12 _x14 _x19 h9)
  have h18 : ¬ p true 0 1 := fun t => c297 h _x23 t _x31 h10 h6 h15
  have h19 : ¬ p true 0 4 := fun t => c633 h t _x23 h15 h6 h10 h4
  have h20 : ¬ p true 1 6 := fun t => c333 h h16 _x23 h8 _x31 t h6
  have h21 : ¬ p true 1 2 := fun t => c317 h h16 _x23 t _x31 h10 h6
  have h22 : ¬ p true 4 6 := fun t => c653 h h16 _x23 h8 h4 t h6
  have h23 : ¬ p false 0 6 := fun t => c258 h t _x4 h17 h3 h0 h1
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c1305 h h18 h21 h2 h20 h19 _x34 t h22)
  have h25 : p true 0 6 := Classical.byContradiction (fun t => c6 h h23 t)
  exact c651 h h25 _x23 h8 h4 h24 h6
theorem c17458 (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c17451 h t _x4 _x5 _x23 h3 _x36 h1 _x31
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 2 4 := fun t => c17453 h t h7 h6 _x4 _x5 _x23 h4 h2 h1 _x31
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 5 6 := fun t => c17454 h t h10 h9 h6 _x4 _x5 h4 h2 _x31
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c17457 h t _x14 h8 _x4 _x5 _x23 _x36 _x19 _x31
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c2332 h t h7 h12 h14 h1 h6
  have h16 : ¬ p true 0 3 := fun t => c653 h t _x23 h10 h1 h14 h6
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : ¬ p false 1 5 := fun t => c124 h _x5 h18 h17 h9 h0 t
  have h20 : ¬ p false 0 6 := fun t => c258 h t _x4 h17 h4 h0 h2
  exact c1970 h h5 h13 _x17 h19 _x14 _x19 h20 _x4 h18 h4 h9
theorem c17459 (_x42 : p true 5 6) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h3 : ¬ p false 3 4 := fun t => c38 h _x5 h2 _x8 t h1 _x14
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 4 6 := fun t => c2332 h h4 _x38 _x42 t _x40 _x39
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 h7 t h0 _x14
  have h9 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h5 h7
  have h10 : ¬ p false 1 4 := fun t => c402 h _x5 h2 t h7 h5 _x14
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  exact c13327 h h12 _x36 h11 _x31 h13 h4 _x40 _x42 _x34 _x39
theorem c17460 (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p false 3 6 := fun t => c17451 h t _x4 _x5 _x23 h2 _x36 h1 _x31
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 2 4 := fun t => c17453 h t h8 h4 _x4 _x5 _x23 h5 h7 h1 _x31
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c17458 h t _x17 _x4 _x5 _x23 _x36 _x19 _x31)
  have h12 : ¬ p false 3 4 := fun t => c38 h _x5 h6 h5 t h10 h11
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c17459 h t h11 h9 h8 h4 _x4 _x5 h5 _x36 h1 _x31
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c468 h _x5 _x4 t h0 h7 h15
  have h17 : ¬ p false 2 3 := fun t => c276 h _x5 h6 h5 t h7 h15
  have h18 : ¬ p false 4 6 := fun t => c384 h _x5 h6 h0 h10 t h15
  have h19 : ¬ p true 2 5 := fun t => c17454 h h15 t h10 h4 _x4 _x5 h5 h7 _x31
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h23 : ¬ p true 0 4 := fun t => c89 h t _x23 h21 h8 _x31 h20
  have h24 : ¬ p true 0 5 := fun t => c631 h t _x23 h21 h4 h22 h1
  have h25 : ¬ p true 0 6 := fun t => c627 h t _x23 h21 h8 h1 h22
  have h26 : ¬ p true 1 2 := fun t => c751 h _x31 t h21 h4 h22 h1
  exact c10786 h h23 h19 _x31 h4 h26 h13 _x36 h22 h6 h9 h25 h24
theorem c17461 (_x24 : p true 0 3) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c751 h _x31 t _x33 _x39 _x41 _x40
  have h1 : ¬ p true 0 5 := fun t => c631 h t _x23 _x33 _x39 _x41 _x40
  have h2 : ¬ p true 3 5 := fun t => c639 h _x27 _x23 _x34 _x40 t _x39
  have h3 : ¬ p true 1 6 := fun t => c447 h _x27 _x23 _x34 _x40 _x31 t
  have h4 : ¬ p true 5 6 := fun t => c671 h _x27 _x24 _x33 _x34 _x40 t
  have h5 : ¬ p true 0 1 := fun t => c67 h _x24 t _x31 _x40 _x34 _x33
  have h6 : ¬ p true 2 5 := fun t => c653 h _x24 _x23 t _x40 _x41 _x39
  exact c1355 h h5 h0 _x29 h3 h1 h6 h2 h4
theorem c17462 (_x4 : p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h2 t)
  have h6 : ¬ p false 3 6 := fun t => c17451 h t _x4 _x5 _x23 h1 _x36 h4 _x31
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17460 h t _x4 _x5 _x23 _x36 _x19 _x31)
  have h9 : ¬ p false 0 6 := fun t => c378 h t _x5 h8 h2 h0 h3
  have h10 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t h0 h2 h8
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : ¬ p true 1 6 := fun t => c447 h h11 _x23 h12 h4 _x31 t
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c338 h _x5 t h3 h14 h2 h8
  have h16 : ¬ p false 2 3 := fun t => c298 h _x5 h5 h14 h3 t h8
  have h17 : ¬ p false 4 6 := fun t => c606 h _x5 _x4 t h14 h2 h8
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : ¬ p true 0 3 := fun t => c17461 h t h19 h18 h12 h11 h7 _x23 h1 h4 _x31
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c348 h _x5 h21 h2 h0 h3 t
  have h23 : ¬ p false 2 5 := fun t => c300 h h21 h5 h14 h3 t h8
  exact c1568 h h15 h16 h10 h23 h9 h6 h17 h22
theorem c17463 (_x33 : p true 2 3) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 5 6 := fun t => c633 h h3 _x23 _x33 _x39 t h7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c348 h _x5 t h5 h0 h6 h9
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c67 h h11 t _x31 h7 _x34 _x33
  have h13 : ¬ p true 2 5 := fun t => c653 h h11 _x23 t h7 h1 _x39
  have h14 : ¬ p true 0 6 := fun t => c17461 h h11 h1 _x33 _x34 t _x39 _x23 h4 h7 _x31
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h18 : ¬ p false 3 6 := fun t => c282 h _x5 h15 h5 t h6 h16
  have h19 : ¬ p false 3 5 := fun t => c378 h h17 _x5 t h5 h0 h6
  exact c8537 h h18 h2 _x13 _x20 _x19 h16 h19 h17 h15 h9 h10
theorem c17464 (_x27 : ¬ p true 0 6) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 5 := fun t => c378 h h3 _x5 t _x8 h0 h2
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c649 h _x25 _x23 t h5 _x39 _x41
  have h7 : ¬ p true 0 5 := fun t => c643 h t _x23 _x34 _x41 _x39 h5
  have h8 : ¬ p true 1 2 := fun t => c763 h _x31 t _x34 _x41 _x39 h5
  have h9 : ¬ p true 0 1 := fun t => c529 h _x25 t _x31 h5 _x39 _x41
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c949 h h9 t h7 _x27 h8 _x33 h6 _x36)
  have h12 : ¬ p false 1 6 := fun t => c376 h h3 _x5 h10 h1 _x8 t
  have h13 : ¬ p true 1 6 := fun t => c581 h _x25 h11 _x39 t _x31 _x40
  exact c11 h h12 h13
theorem c17465 (_x22 : p true 0 1) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 5 6 := fun t => c417 h _x23 _x22 _x31 t _x41 _x34
  have h2 : ¬ p true 0 3 := fun t => c533 h t _x22 _x31 _x40 _x41 _x39
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  exact c348 h _x5 h4 _x8 h0 _x15 h3
theorem c17466 (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 0 1 := fun t => c17465 h t _x41 _x39 _x34 _x5 _x23 _x8 h0 _x40 _x31
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c17464 h t _x33 _x41 _x39 _x34 _x25 _x5 _x23 _x8 _x36 _x40 _x31)
  have h5 : ¬ p true 1 6 := fun t => c447 h h4 _x23 _x34 _x40 _x31 t
  have h6 : ¬ p true 3 5 := fun t => c639 h h4 _x23 _x34 _x40 t _x39
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  exact c298 h _x5 h2 h7 h0 h3 h8
theorem c17467 (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : ¬ p true 0 1 := fun t => c17465 h t h7 _x39 _x34 _x5 _x23 h4 h5 h6 _x31
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c17466 h t h7 _x39 _x34 h2 _x5 _x23 h4 _x36 h6 _x31)
  have h11 : ¬ p true 1 6 := fun t => c859 h t _x31 h6 _x34 h10 _x39
  have h12 : ¬ p true 0 5 := fun t => c631 h t _x23 h10 _x39 h7 h6
  have h13 : ¬ p true 1 2 := fun t => c751 h _x31 t h10 _x39 h7 h6
  have h14 : ¬ p true 5 6 := fun t => c633 h h2 _x23 h10 _x39 t h6
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c17463 h h10 t _x20 _x39 _x34 _x5 _x23 _x36 _x19 _x31)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 0 3 := fun t => c348 h _x5 t h4 h0 h5 h16
  have h18 : ¬ p false 1 4 := fun t => c396 h _x5 h9 t h15 h5 h16
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : ¬ p true 2 5 := fun t => c653 h h19 _x23 t h6 h7 _x39
  have h22 : ¬ p true 3 5 := fun t => c93 h h19 _x23 _x34 h20 _x31 t
  exact c1355 h h8 h13 h3 h11 h12 h21 h22 h14
theorem c17468 (_x41 : p true 4 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c17467 h t _x39 _x34 _x5 _x23 _x36 _x19 _x31)
  have h2 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 0 1 := fun t => c17465 h t _x41 _x39 _x34 _x5 _x23 h5 h6 h7 _x31
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c17466 h t _x41 _x39 _x34 h3 _x5 _x23 h5 _x36 h7 _x31)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h11 : ¬ p true 5 6 := fun t => c633 h h3 _x23 h9 _x39 t h7
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c348 h _x5 t h5 h0 h6 h12
  have h14 : ¬ p false 2 4 := fun t => c384 h _x5 h10 h0 t h1 h12
  have h15 : ¬ p false 2 3 := fun t => c276 h _x5 h10 h5 t h6 h12
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h17 : ¬ p true 2 5 := fun t => c653 h h16 _x23 t h7 _x41 _x39
  have h18 : ¬ p true 0 6 := fun t => c17461 h h16 _x41 h9 _x34 t _x39 _x23 h4 h7 _x31
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h21 : ¬ p false 3 6 := fun t => c282 h _x5 h10 h5 t h6 h19
  have h22 : ¬ p false 1 4 := fun t => c402 h _x5 h10 t h1 h6 h19
  have h23 : ¬ p false 3 5 := fun t => c378 h h20 _x5 t h5 h0 h6
  exact c1621 h h13 h15 h23 h21 h2 h22 h14 _x19
theorem c17469 (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x1 : p false 0 1) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 h1 t _x15 h2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c348 h _x5 t h1 h0 _x15 h2
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : ¬ p false 1 4 := fun t => c402 h _x5 _x1 t _x20 _x15 h7
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c93 h h6 _x23 _x34 h9 _x31 t
  have h11 : ¬ p true 0 5 := fun t => c119 h t h6 h4 _x34 h9 _x31
  exact c1355 h _x22 _x28 _x29 _x32 h11 _x35 h10 _x42
theorem c17470 (_x42 : ¬ p true 5 6) (_x1 : p false 0 1) (_x41 : ¬ p true 4 6) (_x20 : p false 4 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 0 3 := fun t => c348 h _x5 t h1 h0 h2 h3
  have h5 : ¬ p false 3 4 := fun t => c504 h _x5 _x1 h1 t _x20 h3
  have h6 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 h1 t h2 h3
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : ¬ p true 0 1 := fun t => c67 h h7 t _x31 _x40 _x34 h9
  have h11 : ¬ p true 1 6 := fun t => c581 h _x25 h7 _x39 t _x31 _x40
  have h12 : ¬ p true 1 2 := fun t => c81 h h7 _x23 t _x31 _x40 h8
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c17469 h t h12 h11 h10 _x42 _x1 _x20 _x34 _x5 _x23 _x29 h2 _x31)
  have h14 : ¬ p true 0 6 := fun t => c651 h t _x23 h13 _x40 h8 _x39
  have h15 : ¬ p true 1 4 := fun t => c101 h h7 _x23 h13 _x31 t h8
  exact c1409 h h10 h12 _x29 h15 h14 _x36 _x41 _x42
theorem c17471 (_x1 : p false 0 1) (_x41 : ¬ p true 4 6) (_x20 : p false 4 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c17470 h t _x1 _x41 _x20 _x39 _x34 _x25 _x5 _x23 _x29 _x36 _x40 _x31)
  have h3 : ¬ p true 0 3 := fun t => c641 h t _x23 _x34 _x40 h2 _x39
  have h4 : ¬ p true 2 3 := fun t => c633 h _x25 _x23 t _x39 h2 _x40
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p false 3 4 := fun t => c152 h h5 _x1 h0 h1 _x20 t
  have h8 : ¬ p false 1 4 := fun t => c174 h h5 _x1 t _x20 h1 h6
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : ¬ p true 1 2 := fun t => c757 h _x31 t _x34 h9 _x39 h2
  have h12 : ¬ p true 0 5 := fun t => c637 h t _x23 _x34 h9 _x39 h2
  have h13 : ¬ p true 2 5 := fun t => c655 h _x25 _x23 t h2 _x39 h9
  have h14 : ¬ p true 0 1 := fun t => c535 h _x25 t _x31 h2 _x39 h9
  have h15 : ¬ p true 0 6 := fun t => c443 h t _x23 _x34 h10 _x31 h2
  exact c949 h h14 h3 h12 h15 h11 h4 h13 _x36
theorem c17472 (_x42 : p true 5 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c17467 h t _x39 _x34 _x5 _x23 _x36 _x19 _x31)
  have h6 : ¬ p true 4 6 := fun t => c17468 h t _x39 _x34 _x5 _x23 _x36 _x19 _x31
  have h7 : ¬ p false 0 1 := fun t => c17471 h t h6 h5 _x39 _x34 h4 _x5 _x23 h2 _x36 h1 _x31
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p true 0 3 := fun t => c641 h t _x23 _x34 h1 _x42 _x39
  have h12 : ¬ p true 2 3 := fun t => c633 h h4 _x23 t _x39 _x42 h1
  have h13 : ¬ p true 1 6 := fun t => c429 h _x23 h8 t _x42 h1 _x34
  have h14 : ¬ p true 3 4 := fun t => c535 h h4 h8 _x31 _x42 _x39 t
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c1761 h h11 h2 h12 h14 t h13 _x36 h6)
  have h20 : ¬ p false 5 6 := fun t => c348 h _x5 h15 h9 h0 h10 t
  have h21 : ¬ p false 2 5 := fun t => c352 h _x5 h15 h9 h17 h10 t
  have h22 : ¬ p false 1 5 := fun t => c360 h _x5 h15 h16 h10 h17 t
  have h23 : ¬ p false 0 2 := fun t => c200 h h15 t h0 h17 h5 h18
  have h24 : ¬ p true 3 5 := fun t => c639 h h19 _x23 _x34 h1 t _x39
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c1074 h h7 h23 h3 t h22 h21 _x19 h20)
  have h26 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h24)
  exact c378 h h25 _x5 h26 h9 h0 h10
theorem c17473 (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x41 : ¬ p true 4 6) (_x20 : p false 4 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 0 2 := fun t => c324 h _x5 t h4 h1 h3 h2
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 0 3 := fun t => c348 h _x5 t h1 h0 h6 h2
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c1737 h _x29 _x33 _x37 t _x32 _x36 _x41 _x42)
  have h11 : ¬ p false 2 5 := fun t => c776 h h1 h0 t h2 _x20 h9
  have h12 : ¬ p false 1 5 := fun t => c744 h t h0 h4 h9 _x20 h2
  have h13 : ¬ p true 0 6 := fun t => c639 h t _x23 _x34 h8 h10 _x39
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c1086 h _x1 h5 h7 _x4 h12 h11 t _x19)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  exact c378 h h15 _x5 h14 h1 h0 h6
theorem c17474 (_x39 : p true 3 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c17467 h t _x39 _x34 _x5 _x23 _x36 _x19 _x31)
  have h8 : ¬ p true 4 6 := fun t => c17468 h t _x39 _x34 _x5 _x23 _x36 _x19 _x31
  have h9 : ¬ p false 0 1 := fun t => c17471 h t h8 h7 _x39 _x34 h2 _x5 _x23 h3 _x36 h6 _x31
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c17472 h t _x39 _x34 _x5 _x23 _x36 _x19 _x31
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c348 h _x5 t h4 h0 h5 h12
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c67 h h14 h10 _x31 h6 _x34 t
  have h16 : ¬ p true 1 6 := fun t => c581 h h2 h14 _x39 t _x31 h6
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c17473 h t h16 h15 h11 h9 h8 h7 _x39 _x34 h1 _x5 _x23 h3 _x36 _x19)
  have h18 : ¬ p true 0 6 := fun t => c531 h t h10 _x31 h6 h17 _x39
  have h19 : ¬ p true 3 5 := fun t => c65 h _x23 h10 _x31 t h17 _x34
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  exact c378 h h20 _x5 h21 h4 h0 h5
theorem c17475 (_x37 : p true 3 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c348 h _x5 t h5 h0 h3 _x21
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c67 h h7 h1 _x31 h2 _x34 t
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c312 h _x5 t h0 h5 h11 _x21
  have h13 : ¬ p true 3 5 := fun t => c65 h _x23 h1 _x31 t _x37 _x34
  have h14 : ¬ p true 2 5 := fun t => c61 h h7 h1 _x31 t _x34 _x37
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : ¬ p false 0 6 := fun t => c378 h t _x5 h15 h5 h0 h3
  have h18 : ¬ p false 2 4 := fun t => c764 h h5 h0 t _x20 _x21 h15
  have h19 : ¬ p false 1 4 := fun t => c748 h t h0 h9 h15 _x21 _x20
  have h20 : ¬ p false 3 4 := fun t => c776 h h5 h0 h16 _x21 _x20 t
  exact c1031 h _x1 h12 h6 h17 h19 h18 h20 _x19
theorem c17476 (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : ¬ p false 0 3 := fun t => c348 h _x5 t h6 h0 h7 h9
  have h11 : ¬ p false 0 2 := fun t => c312 h _x5 t h0 h6 h3 h9
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : ¬ p true 2 3 := fun t => c67 h h12 h1 _x31 h8 _x34 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p true 3 4 := fun t => c17475 h t h9 _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c776 h h6 h0 t h9 _x20 h16
  have h18 : ¬ p false 1 5 := fun t => c744 h t h0 h14 h16 _x20 h9
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c1086 h _x1 h11 h10 h4 h18 h17 t _x19)
  have h21 : ¬ p false 0 6 := fun t => c378 h t _x5 h20 h6 h0 h7
  have h22 : ¬ p false 1 4 := fun t => c748 h t h0 h14 h20 h9 _x20
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c6 h h21 t)
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : ¬ p true 1 6 := fun t => c447 h h23 _x23 _x34 h8 _x31 t
  have h26 : ¬ p true 4 6 := fun t => c407 h h23 h1 _x31 h19 _x34 t
  have h27 : ¬ p true 3 5 := fun t => c93 h h12 _x23 _x34 h24 _x31 t
  exact c1737 h h5 h13 h15 h27 h25 _x36 h26 _x42
theorem c17477 (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c17476 h t _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31)
  have h2 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 0 2 := fun t => c312 h _x5 t h0 h6 h3 _x21
  have h9 : ¬ p false 2 5 := fun t => c776 h h6 h0 t _x21 _x20 _x16
  have h10 : ¬ p false 1 5 := fun t => c744 h t h0 _x12 _x16 _x20 _x21
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c1086 h _x1 h8 _x3 h4 h10 h9 t _x19)
  have h12 : ¬ p false 0 6 := fun t => c378 h t _x5 h11 h6 h0 h7
  have h13 : ¬ p false 1 4 := fun t => c748 h t h0 _x12 h11 _x21 _x20
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  exact c443 h h14 _x23 _x34 h15 _x31 h1
theorem c17478 (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c378 h t _x5 _x17 _x8 h0 _x15
  have h2 : ¬ p false 0 2 := fun t => c338 h _x5 t _x15 _x11 _x8 _x17
  have h3 : ¬ p false 1 5 := fun t => c782 h t h0 _x15 _x20 _x16 _x17
  have h4 : ¬ p false 2 5 := fun t => c766 h _x11 h0 t _x17 _x16 _x20
  exact c1074 h _x1 h2 _x4 h1 h3 h4 _x19 _x21
theorem c17479 (_x3 : ¬ p false 0 3) (_x16 : p false 3 4) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 2 3 := fun t => c67 h _x24 h0 _x31 h1 _x34 t
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c17476 h t _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31)
  have h5 : ¬ p true 1 6 := fun t => c429 h _x23 h0 t h4 h1 _x34
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h8 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p false 5 6 := fun t => c17477 h t _x3 _x16 h3 _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31
  have h12 : ¬ p false 3 5 := fun t => c17478 h t h11 _x16 h6 _x1 _x20 h7 _x5 h9 h10 _x19
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c93 h _x24 _x23 _x34 t _x31 h13
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c13106 h h15 h3 _x20 h9 h12 _x16 h10 h6 t h11
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c1082 h _x1 h16 _x3 h7 t h12 _x19 h11)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c1083 h _x1 h16 _x3 h7 t h12 _x19 h11)
  exact c850 h h6 h18 h17 h3 _x16 _x20
theorem c17480 (_x16 : p false 3 4) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 3 := fun t => c67 h _x24 h1 _x31 h2 _x34 t
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c17476 h t _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31)
  have h6 : ¬ p true 1 6 := fun t => c429 h _x23 h1 t h5 h2 _x34
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h11 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c17479 h t _x16 _x24 _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31)
  have h15 : ¬ p false 5 6 := fun t => c348 h _x5 h14 h12 h0 h13 t
  have h16 : ¬ p false 1 5 := fun t => c368 h _x5 h14 h9 h13 h0 t
  have h17 : ¬ p false 2 5 := fun t => c366 h _x5 h14 h9 h7 h0 t
  have h18 : ¬ p false 0 2 := fun t => c200 h h14 t h0 h7 _x20 _x16
  have h19 : ¬ p false 3 5 := fun t => c17478 h t h15 _x16 h7 _x1 _x20 h10 _x5 h12 h13 _x19
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c1074 h _x1 h18 h10 t h16 h17 _x19 h15)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h22 : ¬ p false 1 4 := fun t => c234 h h20 h14 h4 h0 t _x20
  have h23 : ¬ p true 1 4 := fun t => c93 h _x24 _x23 _x34 t _x31 h21
  exact c9 h h22 h23
theorem c17481 (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c17476 h t _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31)
  have h4 : ¬ p true 1 6 := fun t => c429 h _x23 h2 t h3 h1 _x34
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p false 3 4 := fun t => c17480 h t _x24 _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c65 h _x23 h2 _x31 t h12 _x34
  have h14 : ¬ p true 2 5 := fun t => c61 h _x24 h2 _x31 t _x34 h12
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : ¬ p false 0 6 := fun t => c378 h t _x5 h15 h9 h0 h10
  have h18 : ¬ p false 0 2 := fun t => c338 h _x5 t h10 h5 h9 h15
  have h19 : ¬ p false 0 3 := fun t => c366 h _x5 t h7 h5 h0 h16
  exact c17061 h h15 h11 _x19 h18 h19 _x20 h16 h5 h17 h10 h9 _x1
theorem c17482 (_x37 : p true 3 4) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c17481 h t _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c17476 h t _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31)
  have h5 : ¬ p true 1 6 := fun t => c429 h _x23 h3 t h4 h2 _x34
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c417 h _x23 h3 _x31 h4 t _x34
  have h8 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h11 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : ¬ p true 2 3 := fun t => c69 h _x23 h3 _x31 h2 _x37 t
  have h15 : ¬ p true 3 5 := fun t => c65 h _x23 h3 _x31 t _x37 _x34
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c1756 h h0 h11 h14 h15 t h5 _x36 h7)
  have h19 : ¬ p false 0 2 := fun t => c338 h _x5 t h13 h6 h12 h17
  exact c17437 h h1 _x20 h10 h9 h16 h18 h17 h19 _x23 _x5 h13 _x19 _x31
theorem c17483 (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c17476 h t _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31)
  have h11 : ¬ p true 4 6 := fun t => c417 h _x23 h9 _x31 h10 t _x34
  have h12 : ¬ p true 1 6 := fun t => c429 h _x23 h9 t h10 h8 _x34
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p true 0 3 := fun t => c17481 h t _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c348 h _x5 h15 h6 h0 h7 t
  have h17 : ¬ p false 1 5 := fun t => c368 h _x5 h15 h2 h7 h0 t
  have h18 : ¬ p false 2 5 := fun t => c366 h _x5 h15 h2 h13 h0 t
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h20 : ¬ p true 3 4 := fun t => c17482 h t _x1 _x20 _x34 _x5 _x23 _x36 _x19 _x31
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h22 : ¬ p false 0 2 := fun t => c200 h h15 t h0 h13 _x20 h21
  have h23 : ¬ p false 3 5 := fun t => c17478 h t h16 h21 h13 _x1 _x20 h3 _x5 h6 h7 _x19
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c1074 h _x1 h22 h3 t h17 h18 _x19 h16)
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c17 h h23 t)
  have h26 : ¬ p false 1 4 := fun t => c242 h h24 h15 h21 t h0 h7
  have h27 : ¬ p true 2 3 := fun t => c63 h h4 h9 _x31 h25 t _x34
  have h28 : ¬ p true 1 4 := fun t => c7163 h h19 h11 h20 h12 h27 _x36 _x34 h5 h10 h9 t h25
  exact c9 h h26 h28
theorem c17484 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c17483 h t _x20 _x34 _x5 _x23 _x36 _x19 _x31)
  have h5 : ¬ p false 3 5 := fun t => c270 h _x5 h4 h0 h3 h2 t
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 2 5 := fun t => c282 h _x5 h4 h8 h2 h3 t
  have h10 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p false 0 3 := fun t => c152 h t h4 h0 h3 _x20 _x16
  have h14 : ¬ p false 0 2 := fun t => c160 h t h4 h8 _x16 _x20 h3
  have h15 : ¬ p false 5 6 := fun t => c504 h _x5 h4 h8 _x16 _x20 t
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c1062 h h14 h13 h10 t h9 h5 _x19 h15)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : ¬ p true 4 6 := fun t => c645 h h16 _x23 _x34 t h18 h6
  have h20 : ¬ p true 1 4 := fun t => c93 h h16 _x23 _x34 t _x31 h6
  have h21 : ¬ p true 1 2 := fun t => c127 h h11 h16 h6 _x31 t _x34
  have h22 : ¬ p false 2 3 := fun t => c142 h h17 h4 h0 t _x16 _x20
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 0 1 := fun t => c63 h h11 t _x31 h6 h23 _x34
  have h25 : ¬ p true 0 6 := fun t => c671 h t h16 h23 _x34 h12 h18
  exact c1411 h h24 h21 h7 h20 h25 _x36 h1 h19
theorem c17485 (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1411 h _x22 _x28 _x29 _x30 t _x36 _x39 _x41)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1407 h _x22 _x28 _x29 _x30 _x36 _x39 _x41 t)
  exact c635 h h0 _x23 _x34 _x37 _x38 h1
theorem c17486 (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 _x38 _x37 _x34
  have h1 : ¬ p true 1 4 := fun t => c93 h _x24 _x23 _x34 t _x31 _x38
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c17485 h t h1 _x28 h0 _x37 _x38 _x39 _x34 _x23 _x29 _x36)
  have h3 : ¬ p true 5 6 := fun t => c657 h _x24 _x23 _x35 t h2 _x37
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c1410 h h0 _x28 _x29 h1 t _x36 _x39 h3)
  exact c691 h h4 _x24 _x38 _x35 _x34 h2
theorem c17487 (_x20 : p false 4 6) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c17483 h t _x20 _x34 _x5 _x23 _x36 _x19 _x31)
  have h9 : ¬ p false 3 5 := fun t => c270 h _x5 h8 h0 h7 h2 t
  have h10 : ¬ p false 2 5 := fun t => c282 h _x5 h8 h6 h2 h7 t
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : ¬ p false 3 4 := fun t => c17484 h t _x20 _x34 _x5 _x23 _x36 _x19 _x31
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 h11 h14 _x34
  have h16 : ¬ p true 1 2 := fun t => c79 h h4 _x23 t _x31 h11 h14
  have h17 : ¬ p true 0 3 := fun t => c17486 h t h16 h14 h12 h11 h1 _x34 _x23 h5 _x36 _x31
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c348 h _x5 h18 h6 h0 h7 t
  have h20 : ¬ p false 1 5 := fun t => c368 h _x5 h18 h2 h7 h0 t
  have h21 : ¬ p false 2 4 := fun t => c148 h h18 h8 h0 t _x20 h2
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c1782 h h3 t h21 h13 h20 h10 h9 h19)
  have h24 : ¬ p false 2 3 := fun t => c174 h h18 h8 h23 _x20 h7 t
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 1 4 := fun t => c89 h h4 _x23 h25 h11 _x31 t
  have h27 : ¬ p true 4 6 := fun t => c629 h h4 _x23 h25 h11 h22 t
  exact c17485 h h27 h26 h16 h15 h14 h11 h1 _x34 _x23 h5 _x36
theorem c17488 (_x16 : ¬ p false 3 4) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c1772 h _x4 t _x16 _x20 _x10 _x14 _x17 _x21)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1767 h _x4 t _x16 _x20 _x10 _x14 _x17 _x21)
  exact c168 h _x3 _x1 h0 h1 _x15 _x18
theorem c17489 (_x17 : ¬ p false 3 5) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 h6 _x37 _x34
  have h8 : ¬ p true 1 2 := fun t => c79 h h3 _x23 t _x31 h6 _x37
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h10 : ¬ p false 2 5 := fun t => c282 h _x5 h9 h4 h2 h5 t
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c453 h h3 _x23 h11 _x31 t h1
  have h13 : ¬ p true 0 6 := fun t => c647 h t _x23 h11 h6 _x37 h1
  have h14 : ¬ p true 0 3 := fun t => c17486 h t h8 _x37 h11 h6 _x39 _x34 _x23 _x29 _x36 _x31
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h18 : ¬ p false 5 6 := fun t => c348 h _x5 h17 h4 h0 h5 t
  have h19 : ¬ p false 1 5 := fun t => c368 h _x5 h17 h2 h5 h0 t
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c17488 h t h19 h18 h17 h10 h9 _x17 _x20 h2 _x4 h5)
  have h21 : ¬ p false 2 4 := fun t => c180 h h17 h9 h15 h5 t h20
  have h22 : ¬ p false 1 4 := fun t => c242 h h16 h17 h20 t h0 h5
  exact c1777 h _x4 h22 h21 _x20 h19 h10 _x17 h18
theorem c17490 (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c802 h _x11 _x8 _x16 t _x14 _x21
  have h1 : ¬ p false 1 4 := fun t => c838 h _x11 t _x16 _x17 _x14 _x15
  exact c1029 h _x1 _x2 _x3 _x6 h1 h0 _x19 _x20
end A5.SevenCert
