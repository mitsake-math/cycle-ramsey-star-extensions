import A5Seven070
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c15453 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c15452 h t _x17 _x12 _x1 _x2 _x10 _x29 _x7
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 1 4 := fun t => c820 h t h6 _x18 h3 h1 h2
  have h8 : ¬ p false 3 4 := fun t => c650 h h5 _x2 h1 h2 t _x18
  exact c1236 h _x1 _x7 h7 _x10 h0 _x12 h8 _x17
theorem c15454 (_x42 : p true 5 6) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 2 3 := fun t => c15449 h t _x42 _x24 _x1 _x2 _x10 _x29 _x7
  have h10 : ¬ p false 3 5 := fun t => c15450 h t h9 _x42 _x24 _x1 _x2 h0 _x10 h1 h2 h4 h3 h6 h7 h8
  have h11 : ¬ p false 0 3 := fun t => c15452 h t h10 h9 _x1 _x2 _x10 _x29 _x7
  have h12 : ¬ p false 3 6 := fun t => c15453 h t h10 h9 _x1 _x2 _x10 _x29 _x7
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1224 h _x1 _x7 _x10 t h11 h9 h10 h12)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c1234 h _x1 _x7 t _x10 h11 h9 h10 h12)
  exact c454 h h5 _x2 h0 h1 h14 h13
theorem c15455 (_x12 : p false 2 3) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15454 h t _x24 _x1 _x2 _x10 _x29 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h5 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 3 := fun t => c674 h h7 t _x12 h2 h4 h6
  have h12 : ¬ p false 1 4 := fun t => c202 h h7 _x2 _x12 h9 t h6
  have h13 : ¬ p false 3 5 := fun t => c626 h h7 _x2 _x12 t h4 h6
  have h14 : ¬ p false 1 6 := fun t => c794 h t h9 _x12 h2 h4 h6
  have h15 : ¬ p false 3 4 := fun t => c622 h h7 _x2 _x12 t h4 h1
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c1233 h _x1 _x7 h12 _x10 h11 h15 h13 t)
  have h19 : ¬ p true 2 5 := fun t => c15433 h _x24 _x2 _x1 h18 t _x10 _x29 _x7
  have h20 : ¬ p false 0 4 := fun t => c632 h t _x2 _x12 h18 h1 h4
  have h21 : ¬ p false 0 5 := fun t => c630 h t _x2 _x12 h18 h6 h4
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h24 : ¬ p true 2 4 := fun t => c127 h h22 _x24 h16 h3 h10 t
  have h25 : ¬ p true 0 2 := fun t => c79 h h22 t h10 h3 h16 h8
  have h26 : ¬ p true 4 6 := fun t => c573 h h22 _x24 h16 h3 h17 t
  have h27 : ¬ p true 2 3 := fun t => c141 h h23 h22 h8 t h10 h3
  have h28 : ¬ p true 3 6 := fun t => c601 h h23 h22 h8 t h17 h3
  exact c1593 h h25 h27 h24 h19 h5 h28 h26 h0
theorem c15456 (_x17 : p false 3 5) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15455 h t _x24 _x1 _x2 _x10 _x29 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 5 6 := fun t => c15454 h t _x24 _x1 _x2 _x10 _x29 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h9 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : ¬ p false 0 3 := fun t => c664 h t _x2 h8 h10 h7 _x17
  have h17 : ¬ p false 1 6 := fun t => c334 h h11 _x2 h5 _x17 h14 t
  have h18 : ¬ p false 1 4 := fun t => c812 h t h14 _x17 h5 h8 h10
  have h19 : ¬ p false 3 4 := fun t => c646 h h11 _x2 h5 _x17 t h10
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c1220 h _x1 h18 _x10 h17 h16 h0 h19 t)
  have h22 : ¬ p false 0 4 := fun t => c15369 h t h3 h16 h19 h18 _x17 _x2 h5 _x10 _x1 h10 _x7
  have h23 : ¬ p true 2 5 := fun t => c15432 h _x17 _x2 h21 t h6 h7 h8 h10 h11 h12
  have h24 : ¬ p false 2 4 := fun t => c638 h h11 _x2 t h7 _x17 h21
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h27 : ¬ p true 4 5 := fun t => c117 h h25 _x24 h1 h15 h6 t
  have h28 : ¬ p true 0 5 := fun t => c141 h t h25 h13 h1 h15 h6
  have h29 : ¬ p true 4 6 := fun t => c237 h h25 _x24 h1 h15 h20 t
  have h30 : ¬ p true 3 5 := fun t => c127 h h25 _x24 t h6 h15 h26
  have h31 : ¬ p true 3 6 := fun t => c183 h h25 h4 h20 t h1 h26
  exact c11438 h h23 h31 h29 h13 h4 h30 _x24 h27 h26 h9 h28
theorem c15457 (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c15455 h t _x24 _x1 _x2 _x10 _x29 _x7
  have h5 : ¬ p false 3 5 := fun t => c15456 h t _x24 _x1 _x2 _x10 _x29 _x7
  have h6 : ¬ p false 0 3 := fun t => c15452 h t h5 h4 _x1 _x2 _x10 _x29 _x7
  have h7 : ¬ p false 3 6 := fun t => c15453 h t h5 h4 _x1 _x2 _x10 _x29 _x7
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c1224 h _x1 _x7 _x10 t h6 h4 h5 h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c1234 h _x1 _x7 t _x10 h6 h4 h5 h7)
  exact c454 h h3 _x2 h0 h1 h9 h8
theorem c15458 (_x1 : ¬ p false 0 1) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : ¬ p true 0 3 := fun t => c15457 h t _x1 _x2 _x10 _x29 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c664 h h7 _x2 h2 h4 h1 t
  have h9 : ¬ p false 2 3 := fun t => c674 h h5 h7 t h0 h1 h4
  exact c15452 h h7 h8 h9 _x1 _x2 _x10 _x29 _x7
theorem c15459 (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h3 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c15458 h t _x2 _x10 _x29 _x7)
  have h11 : ¬ p false 3 5 := fun t => c506 h h5 h10 h8 t h1 h4
  have h12 : ¬ p false 3 4 := fun t => c160 h _x2 h10 h8 t h4 h2
  have h13 : ¬ p false 1 6 := fun t => c424 h _x2 h10 t h4 h1 h0
  have h14 : ¬ p false 1 4 := fun t => c398 h h5 h10 t h1 h0 h2
  have h15 : ¬ p false 3 6 := fun t => c15428 h t _x10 h11 h0 h10 h2 h4 h6 h7 h8 h9
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c1213 h _x7 h14 _x10 h13 t h12 h11 h15)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c1212 h _x7 h14 _x10 h13 t h12 h11 h15)
  exact c674 h h5 h16 h17 h0 h1 h4
theorem c15460 (_x17 : p false 3 5) (_x12 : p false 2 3) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h1 : ¬ p false 0 2 := fun t => c15459 h t _x10 _x29 _x7
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h7 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h7)
  have h9 : ¬ p false 1 6 := fun t => c794 h t h4 _x12 h5 h6 h8
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c201 h _x24 h2 h3 h10 t h0
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h13 : ¬ p false 0 3 := fun t => c674 h h12 t _x12 h5 h6 h8
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h15 : ¬ p true 4 5 := fun t => c81 h _x24 h2 h3 h14 t h0
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h17 : ¬ p true 2 5 := fun t => c101 h _x24 h2 t h14 h16 h0
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h19 : ¬ p false 1 4 := fun t => c812 h t h4 _x17 h5 h18 h8
  have h20 : ¬ p false 0 4 := fun t => c724 h h12 t h6 _x17 _x12 h18
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c883 h h1 h13 h20 t _x7 h19 _x10 h9)
  have h23 : ¬ p true 3 5 := fun t => c79 h h21 h2 h3 h14 t h0
  have h24 : ¬ p true 3 6 := fun t => c199 h h21 h2 h3 h10 t h0
  have h25 : ¬ p false 2 4 := fun t => c734 h h12 h22 _x17 _x12 t h8
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c1893 h t h17 h23 h15 h7 _x36 h24 h11)
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h25 t)
  exact c125 h h26 _x24 h0 h27 h3 h14
theorem c15461 (_x12 : p false 2 3) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h1 : ¬ p true 2 6 := fun t => c15288 h _x1 h0 _x24 t _x29 _x7
  have h2 : ¬ p false 0 2 := fun t => c15459 h t _x10 _x29 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 0 3 := fun t => c674 h h8 t _x12 h4 h0 h7
  have h14 : ¬ p false 1 6 := fun t => c794 h t h11 _x12 h4 h0 h7
  have h15 : ¬ p false 3 5 := fun t => c15460 h t _x12 h1 _x24 _x10 _x29 _x7
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c93 h _x24 h3 t h9 h5 h16
  have h18 : ¬ p true 0 5 := fun t => c75 h t h3 h12 h9 h10 h16
  have h19 : ¬ p true 0 4 := fun t => c79 h t h3 h12 h5 h16 h10
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h23 : ¬ p false 3 6 := fun t => c738 h h8 h21 h0 h20 _x12 t
  have h24 : ¬ p false 3 4 := fun t => c730 h h8 h21 h4 _x12 t h7
  have h25 : ¬ p false 1 4 := fun t => c132 h h21 h22 t h11 _x12 h4
  exact c1218 h _x1 h25 _x10 h14 h13 h24 h15 h23
theorem c15462 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x26 : ¬ p true 0 5) (_x35 : ¬ p true 2 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p true 4 5 := fun t => c81 h _x24 _x23 _x28 _x31 t _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 1 6 := fun t => c558 h h0 _x3 _x8 t _x20 _x19
  have h4 : ¬ p false 0 4 := fun t => c692 h t _x3 _x17 _x14 _x15 _x20
  have h5 : ¬ p false 2 4 := fun t => c690 h h2 _x3 _x17 _x14 t _x20
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h9 : ¬ p true 4 6 := fun t => c201 h _x24 _x23 _x28 h6 t _x37
  have h10 : ¬ p true 3 5 := fun t => c79 h h7 _x23 _x28 _x31 t _x37
  have h11 : ¬ p true 3 6 := fun t => c199 h h7 _x23 _x28 h6 t _x37
  exact c11438 h _x35 h11 h9 _x37 _x22 h10 _x24 h1 h8 _x27 _x26
theorem c15464 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 4 6 := fun t => c201 h _x24 _x23 _x28 _x32 t _x37
  have h3 : ¬ p true 2 4 := fun t => c11512 h _x35 _x37 _x26 h2 _x24 _x22 _x30 _x23 _x40 t _x27
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1893 h _x26 _x35 _x38 _x40 _x27 _x36 t h2)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  exact c10692 h _x18 h4 _x28 _x20 _x32 _x17 _x14 h5 h1 h0
theorem c15465 (_x38 : ¬ p true 3 5) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x17 : p false 3 5) (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c15464 h t _x38 _x18 _x17 _x26 _x40 _x35 _x36 _x24 _x22 _x23 _x14 _x20 _x27 _x30 _x37 _x28
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1896 h _x26 _x35 _x38 _x40 _x27 h0 _x36 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c1895 h _x26 _x35 _x38 _x40 _x27 h0 _x36 t)
  exact c197 h _x24 _x23 _x28 _x30 h2 h1
theorem c15466 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p true 4 5 := fun t => c81 h _x24 _x23 _x28 _x31 t _x37
  have h2 : ¬ p true 2 5 := fun t => c101 h _x24 _x23 t _x31 _x30 _x37
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c15465 h t _x18 _x28 _x17 _x26 h1 h2 _x36 _x24 _x22 _x23 _x14 _x20 _x27 _x30 _x37)
  have h4 : ¬ p true 2 4 := fun t => c93 h _x24 _x23 t _x30 _x31 h3
  have h5 : ¬ p true 0 4 := fun t => c79 h t _x23 _x28 _x31 h3 _x37
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  exact c712 h h0 h7 h6 _x15 _x18 _x17
theorem c15467 (_x17 : p false 3 5) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h2 : ¬ p false 0 2 := fun t => c15459 h t _x10 _x29 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 2 3 := fun t => c15461 h t _x24 _x1 _x10 _x29 _x7
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c87 h t h3 h6 h1 h0 h4
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 4 5 := fun t => c81 h _x24 h3 h9 h4 t h1
  have h11 : ¬ p true 2 5 := fun t => c101 h _x24 h3 t h4 h0 h1
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h13 : ¬ p true 2 6 := fun t => c15288 h _x1 h12 _x24 t _x29 _x7
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h17 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h17)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h21 : ¬ p false 1 4 := fun t => c812 h t h20 _x17 h15 h16 h18
  have h22 : ¬ p false 0 3 := fun t => c15462 h t _x17 h7 h11 _x24 h14 h3 h15 h4 h12 h16 h18 h17 h1 h20 h9
  have h23 : ¬ p false 3 6 := fun t => c15466 h t _x17 h7 h13 _x24 h14 h3 h15 h4 h16 h18 h17 h0 h1 h9
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c1235 h _x1 _x7 h21 _x10 h22 h5 t h23)
  have h26 : ¬ p true 4 6 := fun t => c197 h _x24 h3 h9 h0 t h24
  have h27 : ¬ p false 2 4 := fun t => c736 h h19 h8 _x17 h25 t h16
  have h28 : ¬ p true 2 4 := fun t => c11512 h h11 h1 h7 h26 _x24 h14 h0 h3 h10 t h17
  exact c13 h h27 h28
theorem c15468 (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15459 h t _x10 _x29 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h6 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 2 3 := fun t => c15461 h t _x24 _x1 _x10 _x29 _x7
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c87 h t h1 h14 h10 h9 h3
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c15467 h t _x24 _x1 _x10 _x29 _x7
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c93 h _x24 h1 t h9 h3 h18
  have h20 : ¬ p true 0 4 := fun t => c79 h t h1 h12 h3 h18 h10
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c12091 h h5 h4 h21 t h16 h2 h13 h22 h17 _x10 _x1 _x7 h11 h8)
  have h24 : ¬ p false 0 3 := fun t => c558 h h16 t h11 h23 h7 h4
  have h25 : ¬ p false 3 4 := fun t => c620 h h8 h16 h4 t h11 h23
  have h26 : ¬ p false 1 4 := fun t => c496 h h8 h16 h2 h21 t h23
  exact c1236 h _x1 _x7 h26 _x10 h24 h13 h25 h17
theorem c15469 (_x25 : p true 0 4) (_x32 : p true 1 6) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c189 h _x23 _x22 _x32 t _x37 _x33
  have h1 : ¬ p true 4 5 := fun t => c69 h _x23 _x22 _x31 t _x37 _x33
  have h2 : ¬ p true 2 5 := fun t => c59 h _x25 _x22 _x31 t _x33 _x37
  have h3 : ¬ p true 3 5 := fun t => c79 h _x25 _x23 _x28 _x31 t _x37
  have h4 : ¬ p true 3 6 := fun t => c199 h _x25 _x23 _x28 _x32 t _x37
  have h5 : ¬ p true 2 6 := fun t => c179 h _x25 _x22 _x32 t _x33 _x37
  exact c1893 h _x26 h2 h3 h1 _x27 h5 h4 h0
theorem c15470 (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15459 h t _x10 _x29 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h6 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 0 3 := fun t => c15468 h t _x1 _x10 _x29 _x7
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c686 h h8 h15 t h4 h2 h5
  have h17 : ¬ p false 2 3 := fun t => c674 h h8 h15 t h2 h4 h7
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c87 h t h1 h18 h10 h9 h3
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c558 h h20 h15 h11 t h7 h4
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : ¬ p true 0 4 := fun t => c15469 h t h22 h19 h18 h13 h1 h3 h6 h10 h12
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h25 : ¬ p false 3 5 := fun t => c692 h h24 h15 t h2 h5 h7
  have h26 : ¬ p false 3 6 := fun t => c700 h h24 h15 t h5 h2 h4
  exact c1222 h _x1 _x7 _x10 h21 h17 h16 h25 h26
theorem c15471 (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c15448 h t _x10 _x29 _x7)
  have h11 : ¬ p false 0 2 := fun t => c15459 h t _x10 _x29 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c15470 h t _x10 _x29 _x7)
  have h14 : ¬ p false 3 5 := fun t => c506 h h4 h13 h7 t h0 h3
  have h15 : ¬ p false 1 4 := fun t => c398 h h4 h13 t h0 h10 h1
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : ¬ p false 3 6 := fun t => c15428 h t _x10 h14 h10 h13 h1 h3 h5 h6 h7 h8
  have h18 : ¬ p true 0 4 := fun t => c79 h t h12 h8 h9 h16 h6
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c420 h h19 h13 t h1 h10 h0
  have h21 : ¬ p false 2 3 := fun t => c156 h h19 h13 h7 t h1 h3
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c1212 h _x7 h15 _x10 h20 h21 t h14 h17)
  exact c13414 h h22 h13 h1 h0 h11 h3 h2 h23 h7 _x7
theorem c15472 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c614 h h1 _x5 _x17 h3 t h2
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15471 h t _x29 _x7)
  have h6 : ¬ p false 3 4 := fun t => c610 h h1 _x5 h5 h3 t h2
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h9 : ¬ p false 2 3 := fun t => c798 h h5 h3 t h8 h2 h7
  have h10 : ¬ p false 0 3 := fun t => c554 h h1 t h3 h5 h7 h2
  have h11 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 h8 t h3 h5
  have h12 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 h8 t h3 _x17
  exact c1230 h _x1 _x7 h4 h12 h10 h9 h6 h11
theorem c15473 (_x34 : p true 2 4) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c31 h _x25 _x22 _x28 _x35 t _x37
  have h1 : ¬ p true 1 5 := fun t => c121 h _x25 _x24 _x33 _x35 t _x30
  have h2 : ¬ p true 4 5 := fun t => c33 h _x24 _x22 _x28 _x35 t _x37
  have h3 : ¬ p true 0 5 := fun t => c123 h t _x24 _x37 _x30 _x28 _x35
  have h4 : ¬ p true 4 6 := fun t => c12247 h _x30 _x34 h3 _x37 _x23 _x33 _x25 _x24 h1 _x36 _x22 t _x28 _x27
  have h5 : ¬ p true 1 6 := fun t => c11425 h t h4 h1 _x22 _x37 h0 _x24 _x23 h2 _x34 _x27 h3
  exact c1900 h h3 h1 h0 h2 _x27 h5 _x36 h4
theorem c15474 (_x17 : p false 3 5) (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15471 h t _x29 _x7)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h6 : ¬ p false 0 3 := fun t => c554 h h4 t h1 h0 h5 h3
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h11 : ¬ p true 0 5 := fun t => c123 h t h7 h10 h8 h9 _x35
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c610 h h4 h12 h0 h1 t h3
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p true 4 5 := fun t => c33 h h7 h14 h9 _x35 t h10
  have h16 : ¬ p true 2 6 := fun t => c15288 h _x1 h5 h7 t _x29 _x7
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h18 : ¬ p false 2 3 := fun t => c798 h h0 h1 t h17 h3 h5
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p false 1 4 := fun t => c614 h h4 h12 _x17 h1 t h3
  have h21 : ¬ p false 0 4 := fun t => c15393 h t h12 h18 h20 _x17 h13 h6 h0 _x1 _x29 _x7
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p false 0 2 := fun t => c15472 h t _x17 h12 _x1 _x29 _x7
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : ¬ p true 2 4 := fun t => c15473 h t h24 h22 _x35 h16 h14 h19 h7 h2 h8 h10 h9
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  have h27 : ¬ p false 3 6 := fun t => c818 h h0 h1 t h17 h26 h5
  have h28 : ¬ p true 3 6 := fun t => c10441 h h15 h17 h13 _x1 _x17 h20 t _x7 h18 _x35 h26 h2 h11
  exact c18 h h27 h28
theorem c15475 (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15471 h t _x29 _x7)
  have h7 : ¬ p false 0 3 := fun t => c554 h h4 t h5 h6 h1 h3
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h10 : ¬ p false 2 3 := fun t => c798 h h6 h5 t h9 h3 h1
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 0 5 := fun t => c123 h t h8 h12 h11 h13 _x35
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c610 h h4 h15 h6 h5 t h3
  have h17 : ¬ p false 3 5 := fun t => c15474 h t _x35 _x1 _x29 _x7
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c129 h t h8 h18 _x35 h13 h11
  have h20 : ¬ p true 0 2 := fun t => c53 h t h0 h11 h12 h18 _x35
  have h21 : ¬ p true 2 4 := fun t => c49 h h8 h0 h11 t _x35 h18
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h25 : ¬ p false 3 6 := fun t => c602 h h4 h22 h1 h6 h5 t
  have h26 : ¬ p false 1 4 := fun t => c462 h h15 h23 h9 h3 t h6
  exact c10730 h _x7 h23 h25 h16 h7 h3 h26 _x1 h10 h24 h15
theorem c15476 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : ¬ p true 2 5 := fun t => c15475 h t _x1 _x29 _x7
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 1 4 := fun t => c812 h t h5 _x17 h3 h4 h1
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15471 h t _x29 _x7)
  have h8 : ¬ p false 3 4 := fun t => c808 h h7 h5 t h1 h4 h3
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h10 : ¬ p false 2 3 := fun t => c798 h h7 h5 t h4 h1 h9
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h12 : ¬ p false 0 3 := fun t => c554 h h11 t h5 h7 h9 h1
  have h13 : ¬ p false 3 6 := fun t => c330 h h11 _x2 h3 h7 h5 t
  have h14 : ¬ p false 1 6 := fun t => c334 h h11 _x2 h3 _x17 h5 t
  exact c1230 h _x1 _x7 h6 h14 h12 h10 h8 h13
theorem c15477 (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x35 : ¬ p true 2 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c201 h _x24 _x23 _x28 _x32 t _x37
  exact c8853 h _x32 _x38 _x25 _x22 _x27 _x37 _x35 _x34 _x24 _x28 _x31 _x40 h0
theorem c15478 (_x26 : p true 0 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c75 h _x26 _x23 _x28 _x30 _x37 t
  have h1 : ¬ p true 1 5 := fun t => c87 h _x26 _x23 _x33 _x37 _x30 t
  have h2 : ¬ p true 4 5 := fun t => c115 h _x26 _x24 _x33 _x28 _x30 t
  have h3 : ¬ p true 1 6 := fun t => c15477 h t h2 h1 h0 _x25 _x23 _x34 _x35 _x22 _x24 _x27 _x37 _x28
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1891 h h1 _x35 h0 h2 _x27 h3 _x36 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c1890 h h1 _x35 h0 h2 _x27 h3 _x36 t)
  exact c197 h _x24 _x23 _x28 _x30 h5 h4
theorem c15479 (_x18 : p false 3 6) (_x23 : p true 0 2) (_x34 : p true 2 4) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p false 2 3 := fun t => c798 h _x10 _x8 t _x15 _x20 _x19
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 0 3 := fun t => c554 h h3 t _x8 _x10 _x19 _x20
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p false 0 4 := fun t => c602 h h3 t _x19 _x10 _x8 _x18
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c15478 h t h7 _x23 _x34 _x35 _x36 _x22 h2 h5 _x27 _x30 _x37 _x28
  have h9 : ¬ p true 1 5 := fun t => c15466 h _x18 _x17 h8 _x36 h5 _x22 _x23 h0 t _x15 _x20 _x27 _x30 _x37 _x28
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c15397 h _x34 h7 _x28 h8 h2 t h9 _x23 _x35 h5 _x22 _x27 _x30 _x37)
  have h11 : ¬ p true 4 6 := fun t => c12247 h _x30 _x34 h8 _x37 _x23 h2 h7 h5 h9 _x36 _x22 t _x28 _x27
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c10715 h h10 _x36 _x28 _x23 h7 _x37 t h11 _x22 h2 _x27 h8)
  exact c10722 h h10 _x23 h7 _x37 _x28 h12 h5 _x30 _x22 h2 h8
theorem c15480 (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15471 h t _x29 _x7)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h2 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 2 5 := fun t => c15475 h t _x1 _x29 _x7
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c808 h h0 h4 t h3 h1 h6
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h10 : ¬ p false 0 3 := fun t => c554 h h9 t h4 h0 h8 h3
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c15288 h _x1 h8 h11 t _x29 _x7
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p false 2 3 := fun t => c798 h h0 h4 t h1 h3 h8
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h19 : ¬ p false 1 4 := fun t => c812 h t h4 _x17 h6 h1 h3
  have h20 : ¬ p false 2 4 := fun t => c15394 h t h14 _x17 h6 h0 _x1 _x29 _x7
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p false 0 2 := fun t => c15476 h t _x17 _x1 _x29 _x7
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : ¬ p false 3 6 := fun t => c15479 h t h23 h21 _x17 h5 h12 h13 h0 h8 h1 h3 h2 h16 h17 h4 h18
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c1230 h _x1 _x7 h19 t h10 h14 h7 h24)
  have h27 : ¬ p true 4 6 := fun t => c197 h h11 h23 h18 h16 t h25
  have h28 : ¬ p true 1 6 := fun t => c185 h h23 h13 t h25 h17 h21
  have h29 : ¬ p false 0 4 := fun t => c604 h h9 t h8 _x17 h4 h26
  have h30 : p true 0 4 := Classical.byContradiction (fun t => c4 h h29 t)
  have h31 : ¬ p true 0 5 := fun t => c15478 h t h30 h23 h21 h5 h12 h13 h15 h11 h2 h16 h17 h18
  have h32 : ¬ p true 3 5 := fun t => c10722 h t h23 h30 h17 h18 h25 h11 h16 h13 h15 h31
  have h33 : p true 1 5 := Classical.byContradiction (fun t => c15396 h h25 h28 h21 h31 h32 t h23 h5 h11 h13 h2 h16 h18)
  have h34 : p true 4 5 := Classical.byContradiction (fun t => c11512 h h5 h17 h31 h27 h11 h13 h16 h23 t h21 h2)
  exact c67 h h11 h13 h33 h34 h21 h15
theorem c15481 (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c15480 h t _x1 _x29 _x7
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15471 h t _x29 _x7)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p true 2 5 := fun t => c15475 h t _x1 _x29 _x7
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c808 h h2 h6 t h5 h3 h8
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h12 : ¬ p false 0 3 := fun t => c554 h h11 t h6 h2 h10 h5
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c15288 h _x1 h10 h13 t _x29 _x7
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p false 2 3 := fun t => c798 h h2 h6 t h3 h5 h10
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h20 : ¬ p false 1 4 := fun t => c450 h h11 _x2 h8 h2 t h5
  have h21 : ¬ p false 3 6 := fun t => c330 h h11 _x2 h8 h2 h6 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1231 h _x1 _x7 h20 t h12 h16 h9 h0)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h24 : ¬ p false 0 4 := fun t => c452 h t _x2 h8 h2 h22 h5
  have h25 : ¬ p false 2 4 := fun t => c446 h h11 _x2 t h10 h2 h22
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h25 t)
  have h28 : ¬ p true 1 6 := fun t => c247 h h26 h13 h23 t h19 h27
  have h29 : ¬ p true 0 5 := fun t => c131 h t h26 h18 h19 h17 h1
  exact c7587 h h17 h14 h4 h7 h29 h26 h15 h28 h23 h27 h19 h1
theorem c15482 (_x18 : p false 3 6) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c77 h _x24 _x23 _x28 _x30 t _x38
  have h1 : ¬ p true 0 5 := fun t => c75 h t _x23 _x28 _x30 _x37 _x38
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c818 h _x10 _x8 _x18 _x15 t _x19
  have h4 : ¬ p false 0 4 := fun t => c602 h h2 t _x19 _x10 _x8 _x18
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h7 : ¬ p true 1 5 := fun t => c65 h _x23 _x22 t _x38 _x37 h5
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c11512 h _x35 _x37 h1 t _x24 _x22 _x30 _x23 h0 h5 _x27)
  exact c12247 h _x30 h5 h1 _x37 _x23 _x33 h6 _x24 h7 _x36 _x22 h8 _x28 _x27
theorem c15483 (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15471 h t _x29 _x7)
  have h6 : ¬ p false 2 3 := fun t => c798 h h5 h4 t h3 h1 h2
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h9 : ¬ p false 0 3 := fun t => c554 h h8 t h4 h5 h2 h1
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p true 2 6 := fun t => c15288 h _x1 h2 h10 t _x29 _x7
  have h16 : ¬ p true 2 5 := fun t => c15475 h t _x1 _x29 _x7
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c808 h h5 h4 t h1 h3 h17
  have h19 : ¬ p false 3 5 := fun t => c15480 h t _x1 _x29 _x7
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : ¬ p false 0 2 := fun t => c15481 h t _x1 _x29 _x7
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h23 : ¬ p true 0 5 := fun t => c75 h t h22 h13 h11 h12 h20
  have h24 : ¬ p true 4 5 := fun t => c77 h h10 h22 h13 h11 t h20
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h26 : ¬ p false 3 6 := fun t => c15482 h t h22 h20 h16 h15 h14 h7 h10 h5 h2 h3 h0 h11 h12 h4 h13
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c18 h h26 t)
  have h28 : ¬ p true 4 6 := fun t => c197 h h10 h22 h13 h11 t h27
  have h29 : ¬ p true 0 4 := fun t => c10722 h h20 h22 t h12 h13 h27 h10 h11 h14 h7 h23
  have h30 : ¬ p true 2 4 := fun t => c11512 h h16 h12 h23 h28 h10 h14 h11 h22 h24 t h0
  have h31 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h29)
  have h32 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h30)
  have h33 : ¬ p false 1 4 := fun t => c470 h h8 h31 t h5 h17 h3
  exact c10728 h h31 h26 h25 h18 h9 h1 h33 _x1 h6 h17 h32 h8
theorem c15484 (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c14479 h t _x29 _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c14981 h t _x29 _x7)
  have h4 : ¬ p true 0 6 := fun t => c15256 h t _x29 _x7
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c12692 h t _x7 _x29 h4)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15346 h t _x29 _x7)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c15431 h t _x29 _x7)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15471 h t _x29 _x7)
  have h10 : ¬ p false 0 3 := fun t => c554 h h5 t h1 h9 h8 h6
  have h11 : ¬ p false 2 3 := fun t => c798 h h9 h1 t h7 h6 h8
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c15483 h t _x29 _x7)
  have h15 : ¬ p false 3 5 := fun t => c506 h h5 h14 h1 t h8 h6
  have h16 : ¬ p false 2 4 := fun t => c410 h h5 h14 h9 h8 t h7
  have h17 : ¬ p false 0 2 := fun t => c412 h t h14 h9 h8 h6 h7
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h21 : ¬ p true 1 5 := fun t => c93 h h12 h20 h19 h3 t h18
  have h22 : ¬ p true 0 5 := fun t => c75 h t h20 h0 h3 h2 h18
  have h23 : ¬ p true 4 5 := fun t => c77 h h12 h20 h0 h3 t h18
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h25 : ¬ p false 3 6 := fun t => c510 h h24 h14 h1 t h6 h8
  have h26 : ¬ p false 3 4 := fun t => c610 h h5 h24 h9 h1 t h6
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  have h28 : p false 2 5 := Classical.byContradiction (fun t => c1433 h h17 _x7 h16 t h10 h26 h15 h25)
  have h29 : ¬ p false 0 4 := fun t => c408 h t h14 h9 h28 h7 h6
  have h30 : p true 0 4 := Classical.byContradiction (fun t => c4 h h29 t)
  have h31 : ¬ p true 2 5 := fun t => c129 h h30 h12 h18 t h0 h3
  exact c7633 h h27 h21 h13 h23 h20 h22 h31 h30 h12 h0 h3
theorem c15485 (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c12010 h _x14 _x7 t h0)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 4 := fun t => c33 h _x24 _x22 h3 h2 _x40 t
  have h5 : ¬ p true 2 6 := fun t => c351 h h1 _x24 h0 _x31 h2 t
  have h6 : ¬ p true 0 4 := fun t => c109 h t _x24 h0 h3 h2 _x40
  have h7 : ¬ p true 5 6 := fun t => c347 h h1 _x24 h0 h3 h2 t
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  exact c666 h h10 _x2 h9 h11 _x17 h8
theorem c15486 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c12010 h _x14 _x7 t h3)
  have h5 : ¬ p true 4 6 := fun t => c387 h h4 h1 h2 h0 _x40 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c662 h h9 _x2 t h6 _x16 _x17
  have h11 : ¬ p false 5 6 := fun t => c624 h h9 _x2 _x12 _x16 h6 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : ¬ p true 2 4 := fun t => c411 h h4 h1 h7 _x40 t h12
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c642 h h9 _x2 h14 h6 t _x17
  have h16 : ¬ p false 0 6 := fun t => c734 h t h9 _x17 _x12 h14 h6
  have h17 : ¬ p false 1 3 := fun t => c90 h h9 _x2 h14 _x9 t _x17
  exact c1380 h _x1 _x7 h17 _x10 h16 h10 h15 h11
theorem c15487 (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c12010 h _x14 _x7 t h3)
  have h9 : ¬ p true 4 6 := fun t => c387 h h8 h1 h6 h7 h0 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 0 3 := fun t => c15485 h t _x14 _x2 h0 _x17 h1 h2 _x7
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c15486 h t _x14 _x9 _x2 h0 _x17 _x12 _x1 _x10 _x7
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c503 h h8 h1 h3 h14 h0 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c552 h h5 h12 t _x9 h10 h16
  have h18 : ¬ p false 2 4 := fun t => c672 h h5 h12 _x12 t h10 h16
  have h19 : ¬ p false 0 4 := fun t => c628 h t _x2 _x12 _x17 h16 h10
  exact c1286 h _x1 _x7 h17 _x10 h19 h18 h13 _x19
theorem c15488 (_x20 : p false 4 6) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 0 6 := fun t => c646 h t _x2 _x14 _x17 _x16 _x20
  have h6 : ¬ p false 2 6 := fun t => c662 h h3 _x2 t _x20 _x16 _x17
  have h7 : ¬ p false 5 6 := fun t => c624 h h3 _x2 _x12 _x16 _x20 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : ¬ p true 0 4 := fun t => c393 h t h0 h4 h8 h9 _x40
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c648 h h11 _x2 _x14 _x17 t _x20
  have h13 : ¬ p false 1 3 := fun t => c13987 h _x14 h11 h5 _x1 h7 _x20 _x12 h3 _x10 h6 t _x7
  exact c1380 h _x1 _x7 h13 _x10 h5 h6 h12 h7
theorem c15489 (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x7 : ¬ p false 1 2) (_x19 : ¬ p false 4 5) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c11858 h _x39 t _x2 _x41 _x19 _x7 _x24 _x27 _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c13101 h _x24 _x19 _x2 _x41 t _x7 _x39 _x27 _x29)
  exact c11864 h _x39 h1 h0 _x2 _x41 _x19 _x7 _x24 _x27 _x29
theorem c15490 (_x24 : p true 0 3) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 3 6 := fun t => c533 h _x24 _x22 _x31 h0 _x41 t
  have h3 : ¬ p true 0 6 := fun t => c555 h t _x24 h1 _x31 h0 _x41
  exact c15489 h h2 _x24 _x7 _x19 _x41 _x2 h1 h3
theorem c15491 (_x8 : p false 1 3) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 0 3 := fun t => c15490 h t h2 _x2 _x19 h1 h0 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c15487 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 4 := fun t => c132 h h9 t _x9 _x8 _x12 h5
  have h12 : ¬ p false 2 4 := fun t => c90 h h9 _x2 t _x9 _x8 _x17
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 t h11 h12 _x19 _x20)
  have h15 : ¬ p true 2 6 := fun t => c483 h _x27 h13 h6 h0 h10 t
  have h16 : ¬ p false 2 6 := fun t => c352 h h9 h4 _x8 h14 t h5
  exact c15 h h16 h15
theorem c15492 (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x8 : ¬ p false 1 3) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15488 h t _x16 _x14 _x2 _x40 _x17 _x12 _x1 _x10 _x7
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 2 4 := fun t => c411 h _x27 h1 h2 _x40 t h5
  have h7 : ¬ p false 0 6 := fun t => c10819 h _x7 h5 h4 _x9 _x1 _x12 _x17 _x14 h6 t h3
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c1381 h _x1 _x7 _x8 _x10 h7 _x15 t h0)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c1379 h _x1 _x7 _x8 _x10 h7 _x15 h0 t)
  exact c654 h _x4 _x2 _x14 h9 h8 _x16
theorem c15493 (_x4 : p false 0 4) (_x8 : ¬ p false 1 3) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15488 h t _x16 _x14 _x2 _x40 _x17 _x12 _x1 _x10 _x7
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15492 h t _x4 _x8 _x27 _x16 _x14 _x9 _x2 _x40 _x17 _x12 _x1 _x10 _x7)
  have h5 : ¬ p false 0 6 := fun t => c718 h t _x4 _x16 _x17 _x14 h4
  have h6 : ¬ p false 3 6 := fun t => c720 h h3 _x4 _x16 t h4 _x14
  have h7 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 h4 t _x17 _x16
  exact c1378 h _x1 _x7 _x8 _x10 h5 h6 h0 h7
theorem c15494 (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c15487 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 4 6 := fun t => c15488 h t h4 h3 _x2 h2 _x17 _x12 _x1 _x10 _x7
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c15490 h t h6 _x2 _x19 h1 h0 _x7
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 0 2 := fun t => c435 h _x27 t h11 h0 h2 h6
  have h13 : ¬ p true 2 5 := fun t => c387 h _x27 h1 h11 t h2 h6
  have h14 : ¬ p true 3 5 := fun t => c507 h _x27 h1 h8 t h2 h6
  have h15 : ¬ p false 1 3 := fun t => c15491 h t _x27 h5 _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h16 : ¬ p false 0 4 := fun t => c15493 h t h15 _x27 h4 h3 _x9 _x2 h2 _x17 _x12 _x1 _x10 _x7
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c1284 h _x1 _x7 h15 _x10 h16 t _x19 h5)
  have h19 : ¬ p true 3 6 := fun t => c603 h _x27 h17 h2 h0 h8 t
  have h20 : ¬ p true 2 6 := fun t => c483 h _x27 h17 h2 h0 h11 t
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c1443 h h12 t h13 h20 h7 _x37 h14 h19)
  have h23 : ¬ p false 5 6 := fun t => c636 h h10 _x2 h18 h4 h21 t
  have h24 : ¬ p true 5 6 := fun t => c383 h _x27 h1 h11 h22 h2 t
  exact c21 h h23 h24
theorem c15495 (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c15487 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 4 6 := fun t => c15488 h t h6 h0 _x2 h1 _x17 _x12 _x1 _x10 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c15494 h t _x37 _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t h9 h4
  have h12 : ¬ p false 1 6 := fun t => c206 h h10 _x2 _x12 h6 _x9 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 h12 t h11 _x19 h7)
  have h15 : ¬ p false 2 6 := fun t => c718 h h10 h14 h6 _x17 h0 t
  have h16 : ¬ p false 5 6 := fun t => c714 h h10 h14 h6 _x12 h0 t
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : ¬ p true 3 5 := fun t => c785 h h4 h5 h17 h8 h1 t
  exact c11954 h h13 h19 h18 h3 h17 h2 h9 h4
theorem c15496 (_x20 : p false 4 6) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c15495 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c15487 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h5)
  have h9 : ¬ p false 3 4 := fun t => c15488 h _x20 t h1 _x2 h2 _x17 _x12 _x1 _x10 _x7
  have h10 : ¬ p true 5 6 := fun t => c503 h h8 h3 h5 h0 h2 t
  have h11 : ¬ p true 3 6 := fun t => c531 h h8 h3 h4 h2 h0 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : ¬ p false 1 3 := fun t => c796 h _x9 t _x12 h1 h12 _x20
  have h15 : ¬ p false 0 4 := fun t => c628 h t _x2 _x12 _x17 h12 _x20
  have h16 : ¬ p false 2 4 := fun t => c642 h h7 _x2 t _x20 h13 _x17
  exact c1286 h _x1 _x7 h14 _x10 h15 h16 h9 _x19
theorem c15497 (_x4 : p false 0 4) (_x27 : p true 0 6) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c15495 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7)
  have h4 : ¬ p true 3 6 := fun t => c531 h _x27 h0 h2 h1 h3 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 5 6 := fun t => c503 h _x27 h0 h6 h3 h1 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c15496 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h10 : ¬ p false 1 3 := fun t => c15491 h t _x27 h9 _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : ¬ p true 0 3 := fun t => c15490 h t h11 _x2 _x19 h0 h2 _x7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c15487 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c15493 h _x4 h10 _x27 t h14 _x9 _x2 h1 _x17 _x12 _x1 _x10 _x7
  have h18 : ¬ p false 1 6 := fun t => c576 h _x4 h13 _x17 h8 t _x9
  have h19 : ¬ p false 2 4 := fun t => c708 h h16 _x4 t _x12 h5 h8
  exact c1262 h _x7 h10 _x10 h18 h19 h17 _x19 h9
theorem c15498 (_x27 : p true 0 6) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15496 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c15495 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c15491 h t _x27 h0 _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h9 : ¬ p true 5 6 := fun t => c503 h _x27 h3 h5 h1 h2 t
  have h10 : ¬ p true 3 6 := fun t => c531 h _x27 h3 h4 h2 h1 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : ¬ p false 0 4 := fun t => c15497 h t _x27 _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c1284 h _x1 _x7 h8 _x10 h13 t _x19 h0)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c1283 h _x1 _x7 h8 _x10 h13 t _x19 h0)
  exact c636 h h7 _x2 h14 h15 h12 h11
theorem c15499 (_x4 : p false 0 4) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c15498 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h2 : ¬ p false 2 4 := fun t => c11192 h t h1 h0
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : ¬ p false 4 6 := fun t => c15496 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c15495 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c15487 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 1 3 := fun t => c102 h _x4 _x2 h6 _x17 t _x9
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c1282 h _x1 _x7 h9 _x10 h2 t _x19 h4)
  have h11 : ¬ p false 5 6 := fun t => c714 h h3 _x4 h10 _x12 h6 t
  have h12 : ¬ p false 2 6 := fun t => c718 h h3 _x4 h10 _x17 h6 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  exact c789 h h0 h8 h14 h13 h7 h5
theorem c15500 (_x9 : p false 1 4) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c15487 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7)
  have h2 : ¬ p false 4 6 := fun t => c15496 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h3 : ¬ p true 0 6 := fun t => c15498 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t h3 h0
  have h6 : ¬ p false 0 4 := fun t => c15499 h t _x9 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c1284 h _x1 _x7 t _x10 h6 h5 _x19 h2)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 t h6 h5 _x19 h2)
  exact c334 h h4 _x2 h1 _x17 h7 h8
theorem c15501 (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 0 3 := fun t => c15485 h t _x14 _x2 _x40 _x17 h2 h3 _x7
  have h9 : ¬ p true 2 6 := fun t => c399 h h1 h2 _x30 _x40 h7 t
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : ¬ p false 3 4 := fun t => c662 h h5 _x2 h11 _x20 t _x17
  have h13 : ¬ p false 0 4 := fun t => c726 h h5 t _x20 h11 _x12 _x17
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : ¬ p true 5 6 := fun t => c503 h h1 h2 h0 h14 _x40 t
  have h17 : ¬ p true 1 6 := fun t => c485 h h1 h15 _x40 h7 h6 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 2 4 := fun t => c672 h h5 h10 _x12 t _x20 h18
  have h21 : ¬ p false 1 3 := fun t => c338 h h5 _x2 h11 h19 t _x17
  exact c8022 h h13 h20 h21 _x1 _x7 _x2 h10 h11 _x10 h12 _x17
theorem c15502 (_x20 : p false 4 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c15500 h t _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h5)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c15501 h t _x20 h1 _x2 h2 _x17 _x12 _x1 _x10 _x7)
  have h11 : ¬ p false 3 4 := fun t => c15488 h _x20 t h10 _x2 h2 _x17 _x12 _x1 _x10 _x7
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c503 h h9 h3 h5 h12 h2 t
  have h14 : ¬ p true 3 6 := fun t => c531 h h9 h3 h4 h2 h12 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p false 0 4 := fun t => c628 h t _x2 _x12 _x17 h15 _x20
  have h18 : ¬ p false 2 4 := fun t => c642 h h7 _x2 t _x20 h16 _x17
  have h19 : ¬ p false 0 3 := fun t => c13408 h _x17 h16 h18 t _x20 h10 _x1 h2 h15 _x2 _x7 _x10
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c1286 h _x1 _x7 t _x10 h17 h18 h11 _x19)
  exact c15192 h h4 _x19 _x1 _x2 h19 h9 h1 h12 h20 h8
theorem c15503 (_x14 : ¬ p false 2 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c12010 h _x14 _x7 t h0)
  exact c387 h h3 _x22 h1 h2 _x40 _x41
theorem c15504 (_x18 : p false 3 6) (_x13 : p false 2 4) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 _x14 t _x18 _x16
  have h4 : ¬ p false 2 6 := fun t => c720 h h2 _x4 _x16 _x18 t _x14
  have h5 : ¬ p false 0 6 := fun t => c732 h t h2 _x14 _x13 _x16 _x18
  exact c1374 h _x1 _x7 _x9 _x10 h5 h4 _x20 h3
theorem c15505 (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x40 : p true 4 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c14058 h _x40 _x20 _x1 _x4 t h0 _x3 h3 _x10 _x15 _x27 _x16 _x8 _x7
  exact c14043 h _x40 _x1 _x4 h4 h0 _x12 _x3 h3 _x10 _x15 _x27 _x16 _x8 _x7
theorem c15506 (_x16 : p false 3 4) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c15503 h t h1 _x40 h0 _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15505 h t _x16 _x8 _x4 _x27 _x3 _x20 _x40 _x12 _x1 _x10 _x7)
  have h7 : ¬ p false 0 6 := fun t => c718 h t _x4 _x16 _x17 h2 h6
  have h8 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 h6 t _x17 _x16
  have h9 : ¬ p false 3 6 := fun t => c720 h h5 _x4 _x16 t h6 h2
  exact c1373 h _x1 _x7 _x9 _x10 h7 h9 _x20 h8
theorem c15507 (_x8 : p false 1 3) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 4 6 := fun t => c15502 h t _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c15503 h t h3 h1 h0 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 0 3 := fun t => c15490 h t h3 _x2 _x19 h0 h5 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c15500 h t _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h9
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c15506 h t _x8 _x4 _x27 h7 h2 h8 _x2 h1 _x17 _x12 _x1 _x10 _x7
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c503 h _x27 h0 h9 h13 h1 t
  have h15 : ¬ p true 3 6 := fun t => c531 h _x27 h0 h5 h1 h13 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p false 1 6 := fun t => c336 h h7 _x2 h4 h16 t _x8
  have h19 : ¬ p false 2 4 := fun t => c708 h h11 _x4 t _x12 h17 h16
  exact c1272 h _x1 _x7 _x10 h18 h19 h12 _x19 h2
theorem c15508 (_x18 : p false 3 6) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c15503 h t h1 _x40 h0 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 h2 t _x18 _x16
  have h5 : ¬ p false 2 4 := fun t => c15504 h _x18 t _x16 _x4 h2 _x20 _x9 _x2 _x1 _x10 _x7
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  exact c383 h _x27 h0 h3 h7 _x40 h6
theorem c15509 (_x16 : p false 3 4) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c15503 h t h1 _x40 h0 _x7)
  have h3 : ¬ p false 3 6 := fun t => c15508 h t _x16 _x4 _x27 _x20 _x9 _x2 _x40 _x1 _x10 _x7
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c4340 h h3 _x10 _x8 _x9 _x7 _x16 _x20 _x17 t _x4 _x2)
  have h5 : ¬ p false 5 6 := fun t => c714 h h4 _x4 _x16 _x12 h2 t
  have h6 : ¬ p false 2 6 := fun t => c718 h h4 _x4 _x16 _x17 h2 t
  exact c1362 h _x7 _x8 _x9 _x10 h6 h3 _x20 h5
theorem c15510 (_x4 : p false 0 4) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15502 h t _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h1 : ¬ p false 1 4 := fun t => c15500 h t _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c15507 h t _x4 _x27 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h9 : ¬ p false 3 4 := fun t => c15509 h t h8 _x4 _x27 h0 h1 _x2 h2 _x17 _x12 _x1 _x10 _x7
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c1282 h _x1 _x7 h8 _x10 t h9 _x19 h0)
  have h12 : ¬ p true 5 6 := fun t => c503 h _x27 h3 h5 h10 h2 t
  have h13 : ¬ p true 3 6 := fun t => c531 h _x27 h3 h4 h2 h10 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  exact c708 h h7 _x4 h11 _x12 h15 h14
theorem c15511 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c636 h h2 _x2 t _x16 _x18 _x21
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c1284 h _x1 _x7 t _x10 _x4 h3 _x19 _x20)
  exact c6874 h _x12 _x2 _x4 _x7 h4 h3 h2 _x10 _x16 _x15 _x19 _x21
theorem c15512 (_x27 : p true 0 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 4 6 := fun t => c15502 h t _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c15503 h t h3 h1 h0 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 0 3 := fun t => c15490 h t h3 _x2 _x19 h0 h5 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c15500 h t _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 0 2 := fun t => c435 h _x27 t h11 h5 h1 h3
  have h13 : ¬ p false 0 4 := fun t => c15510 h t _x27 _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c603 h _x27 h14 h1 h5 h10 t
  have h16 : ¬ p true 5 6 := fun t => c9944 h _x27 h12 h11 t h14 h9 h0 h15 h1 h10
  have h17 : ¬ p true 2 6 := fun t => c483 h _x27 h14 h1 h5 h11 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h21 : ¬ p false 3 4 := fun t => c15511 h t h20 h19 h18 h13 h2 _x2 _x19 _x12 _x1 _x10 _x7
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1273 h _x1 _x7 _x10 t h13 h21 _x19 h2)
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c1283 h _x1 _x7 t _x10 h13 h21 _x19 h2)
  exact c336 h h7 _x2 h4 h19 h22 h23
theorem c15513 (_x16 : p false 3 4) (_x4 : p false 0 4) (_x27 : ¬ p true 0 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c15503 h t _x41 _x40 _x22 _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 5 6 := fun t => c714 h h2 _x4 _x16 _x12 h3 t
  have h7 : ¬ p false 2 6 := fun t => c718 h h2 _x4 _x16 _x17 h3 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : ¬ p true 0 2 := fun t => c417 h t _x22 _x31 h8 _x41 h1
  have h11 : ¬ p true 3 5 := fun t => c765 h h0 h5 h1 _x41 h8 t
  have h12 : ¬ p true 2 3 := fun t => c793 h _x31 h0 t h1 _x41 h8
  have h13 : ¬ p true 3 6 := fun t => c761 h h0 h5 h1 _x40 h8 t
  have h14 : ¬ p true 3 4 := fun t => c789 h h0 h5 h9 h8 _x40 t
  have h15 : ¬ p true 0 4 := fun t => c393 h t _x22 h5 h9 h8 _x40
  exact c987 h h10 h15 h4 _x27 h12 h14 h11 h13
theorem c15514 (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c15503 h t h2 h1 h0 _x7)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c1282 h _x1 _x7 t _x10 _x13 _x16 _x19 _x20)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c1272 h _x1 _x7 _x10 t _x13 _x16 _x19 _x20)
  exact c334 h _x6 _x2 h3 _x17 h4 h5
theorem c15515 (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p false 4 6 := fun t => c15502 h t _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c15503 h t h5 h0 h1 _x7)
  have h7 : ¬ p true 0 6 := fun t => c15512 h t _x2 _x19 _x17 _x12 _x1 _x10 _x7
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t h7 h3
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c15514 h t h9 h8 h4 _x2 _x19 _x17 _x1 _x10 _x7)
  have h11 : ¬ p false 0 4 := fun t => c15513 h h10 t h7 h5 h0 _x17 _x12 h1 h2 _x7
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c1284 h _x1 _x7 t _x10 h11 h9 _x19 h4)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 t h11 h9 _x19 h4)
  exact c334 h h8 _x2 h6 _x17 h12 h13
theorem c15516 (_x35 : p true 2 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x12 : p false 2 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c411 h _x27 _x22 _x31 _x40 t _x36
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t _x23
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 _x31 _x35 _x36
  have h6 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  have h7 : ¬ p true 3 6 := fun t => c331 h _x27 _x23 _x35 _x31 _x29 t
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c1645 h h5 t h2 h7 _x25 h6 h0 _x41)
  have h10 : ¬ p false 5 6 := fun t => c672 h h4 h8 _x12 h1 _x20 t
  have h11 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 _x29 h9 _x35 t
  exact c21 h h10 h11
theorem c15517 (_x4 : p false 0 4) (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 0 2 := fun t => c15515 h t _x19 _x17 _x12 _x1 _x10 _x7
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h5)
  have h7 : ¬ p true 4 6 := fun t => c435 h h6 h2 h3 h0 h4 t
  have h8 : ¬ p true 3 5 := fun t => c5792 h _x12 h5 t h2
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c726 h h11 _x4 _x20 t _x12 _x17
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c483 h h6 t h4 h0 h3 h13
  have h15 : ¬ p true 2 4 := fun t => c411 h h6 h9 h0 h4 t h13
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c734 h t h11 _x17 _x12 h16 _x20
  have h18 : ¬ p true 2 5 := fun t => c15516 h t h14 h13 h7 h6 _x20 h2 h4 _x12 h9 h0 h5
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 3 6 := fun t => c728 h h11 _x4 _x20 t _x12 h19
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c10696 h h14 h18 h8 h2 t h13 h21 h7 h9 h15 h10)
  have h23 : ¬ p true 0 3 := fun t => c345 h t h2 h13 h22 h0 h5
  have h24 : ¬ p true 1 4 := fun t => c431 h h6 h2 h3 t h4 h22
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  have h27 : ¬ p false 5 6 := fun t => c672 h h11 h25 _x12 h16 _x20 t
  have h28 : ¬ p false 1 3 := fun t => c132 h h11 _x4 h26 t _x12 h19
  exact c1380 h _x1 _x7 h28 _x10 h17 h12 h20 h27
theorem c15518 (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x2 : ¬ p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 2 3 := fun t => c85 h h4 h1 t h0 h3 h2
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 2 6 := fun t => c483 h _x27 h4 h2 h3 h6 t
  have h8 : ¬ p true 4 6 := fun t => c435 h _x27 h1 h6 h3 h2 t
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p true 0 3 := fun t => c109 h h4 t h0 h6 h12 h2
  have h14 : ¬ p true 3 4 := fun t => c41 h h1 h9 h0 t h2 h12
  have h15 : ¬ p true 1 6 := fun t => c485 h _x27 h4 h2 h12 h6 t
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1742 h h13 h5 h14 _x38 h15 h7 h8 t)
  have h20 : ¬ p true 1 4 := fun t => c431 h _x27 h1 h6 t h2 h19
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c564 h h11 h16 h17 h21 h18 t
  have h23 : ¬ p false 0 6 := fun t => c616 h t h11 _x17 h17 h21 h18
  exact c1074 h _x1 _x2 _x4 h23 _x10 _x14 _x19 h22
theorem c15519 (_x8 : p false 1 3) (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c812 h t _x8 _x17 _x14 _x15 _x20
  have h1 : ¬ p false 1 6 := fun t => c810 h t _x8 _x17 _x14 _x13 _x20
  exact c878 h _x2 _x3 _x4 _x6 _x7 h0 _x10 h1
theorem c15520 (_x16 : p false 3 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c730 h t h4 _x14 _x12 _x16 _x20
  have h6 : ¬ p false 0 3 := fun t => c688 h h4 t _x16 _x20 _x15 _x14
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c97 h h7 h0 t _x40 h1 h2
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c15519 h t h9 h6 h5 _x14 _x15 _x4 _x20 _x2 _x17 _x10 _x7
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c881 h _x2 h6 _x4 h5 _x7 h10 t _x10)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c5094 h h10 t _x4 _x2 _x18 _x20 h5 h6 _x14 _x7 _x12)
  exact c830 h h12 h11 h9 _x14 _x17 _x18
theorem c15521 (_x20 : p false 4 6) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p false 0 2 := fun t => c15515 h t _x19 _x17 _x12 _x1 _x10 _x7
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h _x12 h0 t h2
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h0)
  have h11 : ¬ p false 0 4 := fun t => c15517 h t _x20 _x19 _x17 _x12 _x1 _x10 _x7
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c603 h h10 h12 h4 h6 h0 t
  have h14 : ¬ p true 2 6 := fun t => c483 h h10 h12 h4 h6 h9 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c15518 h t h11 h10 h3 h1 _x19 _x17 _x1 _x10 _x7)
  have h18 : ¬ p false 3 4 := fun t => c15520 h t h17 h16 h15 h11 _x20 h1 h4 _x17 _x12 _x10 _x7
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c503 h h10 h5 h0 h19 h4 t
  have h21 : ¬ p true 0 3 := fun t => c81 h t h2 h9 h6 h4 h19
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h24 : ¬ p false 2 4 := fun t => c672 h h8 h23 _x12 t _x20 h22
  have h25 : p false 1 3 := Classical.byContradiction (fun t => c1286 h _x1 _x7 t _x10 h11 h24 h18 _x19)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c1276 h _x1 _x7 _x10 t h11 h24 h18 _x19)
  exact c352 h h8 h23 h25 h26 h16 h17
theorem c15522 (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 2 := fun t => c15515 h t _x19 _x17 _x12 _x1 _x10 _x7
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p false 4 6 := fun t => c15521 h t _x19 _x17 _x12 _x1 _x10 _x7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c15503 h t h10 h6 h0 _x7)
  have h12 : ¬ p true 0 6 := fun t => c435 h t h8 h5 h1 h6 h10
  have h13 : ¬ p true 2 6 := fun t => c413 h h8 h0 h1 h6 h10 t
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h15 : ¬ p false 2 4 := fun t => c11192 h t h12 h2
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h12 h2)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h12 h2)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h19 : ¬ p true 5 6 := fun t => c417 h h8 h0 h1 t h10 h17
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c7509 h t _x12 h15 _x10 h9 h16 h4 _x1 h11 h18 _x19 h20)
  have h22 : ¬ p false 0 4 := fun t => c15513 h h21 t h12 h10 h6 _x17 _x12 h0 h1 _x7
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c12202 h h21 t h4 h18 h22 _x12 _x17 _x10 _x1 h9 _x7 h14)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c1284 h _x1 _x7 t _x10 h22 h15 _x19 h9)
  exact c352 h h4 h16 h24 h23 h18 h11
theorem c15523 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h1 : ¬ p false 0 6 := fun t => c626 h t _x2 _x12 _x17 h0 _x20
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c630 h h4 _x2 _x12 t _x20 h0
  have h6 : ¬ p false 5 6 := fun t => c628 h _x4 _x2 _x12 _x17 t _x20
  have h7 : ¬ p false 2 6 := fun t => c726 h h4 _x4 _x20 t _x12 _x17
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c1380 h _x1 _x7 t _x10 h1 h7 h5 h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c1375 h _x1 _x7 t _x10 h1 h7 h5 h6)
  exact c82 h h4 _x2 _x12 h8 h9 h0
theorem c15524 (_x16 : p false 3 4) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h1 : ¬ p false 0 6 := fun t => c626 h t _x2 _x12 _x17 h0 _x20
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c630 h h4 _x2 _x12 t _x20 h0
  have h6 : ¬ p false 2 6 := fun t => c662 h h4 _x2 t _x20 _x16 _x17
  have h7 : ¬ p false 5 6 := fun t => c624 h h4 _x2 _x12 _x16 _x20 t
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c1380 h _x1 _x7 t _x10 h1 h6 h5 h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c1375 h _x1 _x7 t _x10 h1 h6 h5 h7)
  exact c82 h h4 _x2 _x12 h8 h9 h0
theorem c15527 (_x32 : p true 1 6) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 5 6 := fun t => c595 h _x27 _x25 _x37 h0 _x31 t
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 6 := fun t => c259 h _x27 _x25 _x37 h0 h2 t
  have h4 : ¬ p true 2 4 := fun t => c255 h _x27 _x25 t h2 h0 _x39
  have h5 : ¬ p true 4 5 := fun t => c603 h _x27 _x25 t _x31 h0 _x39
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h7 : ¬ p true 2 3 := fun t => c261 h _x27 _x25 _x37 t h2 _x32
  have h8 : ¬ p true 0 2 := fun t => c199 h _x25 t h2 _x32 _x39 _x37
  have h9 : ¬ p true 3 5 := fun t => c599 h _x27 _x25 _x37 t _x31 _x32
  exact c1543 h h8 h7 h4 h3 h6 h9 h5 h1
theorem c15528 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 3 6 := fun t => c630 h h5 _x2 _x12 t _x20 h2
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 0 4 := fun t => c15523 h t _x2 _x20 _x17 _x12 _x1 _x10 _x7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c603 h h1 h10 t h3 h0 h8
  have h12 : ¬ p true 2 4 := fun t => c255 h h1 h10 t h6 h0 h8
  have h13 : ¬ p false 3 4 := fun t => c15524 h t _x2 _x20 _x17 _x12 _x1 _x10 _x7
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c259 h h1 h10 h14 h0 h6 t
  have h16 : ¬ p true 5 6 := fun t => c595 h h1 h10 h14 h0 h3 t
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : ¬ p true 1 6 := fun t => c15527 h t h14 h10 h8 h1 h3 _x7
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c458 h h5 _x2 h17 h19 t h2
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : ¬ p true 0 2 := fun t => c195 h h1 t h6 h21 h14 h8
  have h23 : ¬ p true 3 5 := fun t => c591 h h1 h10 h21 h3 t h8
  have h24 : ¬ p true 2 3 := fun t => c251 h h1 h10 h21 h6 t h8
  exact c1543 h h22 h24 h12 h15 h4 h23 h11 h16
theorem c15529 (_x40 : p true 4 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 6 := fun t => c726 h h2 _x4 _x20 t _x12 _x17
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p false 0 2 := fun t => c15528 h t _x20 _x17 _x12 _x1 _x10 _x7
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c5792 h _x12 h0 t h6
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h0)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 4 6 := fun t => c435 h h8 h6 h12 h11 _x40 t
  have h14 : ¬ p true 0 4 := fun t => c483 h h8 t _x40 h11 h12 h4
  have h15 : ¬ p true 2 4 := fun t => c411 h h8 h10 h11 _x40 t h4
  have h16 : ¬ p true 2 5 := fun t => c15516 h t h14 h4 h13 h8 _x20 h6 _x40 _x12 h10 h11 h0
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : ¬ p false 0 6 := fun t => c734 h t h2 _x17 _x12 h17 _x20
  have h20 : ¬ p false 3 6 := fun t => c728 h h2 _x4 _x20 t _x12 h18
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 3 4 := fun t => c531 h h8 h10 h11 _x40 t h21
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c10696 h h14 h16 h7 h6 t h4 h21 h13 h10 h15 h1)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h25 : ¬ p true 0 3 := fun t => c345 h t h6 h4 h23 h11 h0
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h25)
  have h27 : ¬ p false 5 6 := fun t => c672 h h2 h26 _x12 h17 _x20 t
  have h28 : ¬ p false 1 3 := fun t => c13130 h h18 _x12 t h9 h26 _x10 h24 _x4 h2 h20
  exact c1380 h _x1 _x7 h28 _x10 h19 h3 h20 h27
theorem c15530 (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1643 h _x24 _x33 _x38 _x39 _x25 _x34 _x40 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1646 h _x24 _x33 _x38 _x39 _x25 t _x34 _x40)
  exact c451 h _x27 _x23 _x35 _x31 h1 h0
theorem c15532 (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c409 h _x25 _x22 _x31 _x35 _x36 t
  exact c8923 h _x25 _x42 _x33 _x24 _x35 _x22 _x38 _x39 _x32 _x23 _x40 h0
theorem c15533 (_x8 : p false 1 3) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h0 _x35 h1
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c331 h _x27 _x23 _x35 h0 _x29 t
  have h5 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t _x23
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c558 h h8 h3 _x8 t _x20 _x19
  have h10 : ¬ p false 5 6 := fun t => c14057 h _x20 _x1 _x4 t _x12 h3 h8 _x10 _x15 _x16 _x8
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : ¬ p true 2 3 := fun t => c323 h _x27 _x23 t _x29 h0 h12
  have h14 : ¬ p true 0 4 := fun t => c15532 h t h13 h12 h11 h2 h4 _x35 _x40 h1 h5 _x23 h6 h0
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c15530 h t h14 h13 h2 h4 _x35 _x40 h5 _x23 _x27 h0)
  have h16 : ¬ p true 1 4 := fun t => c443 h _x27 _x23 h15 t h0 h12
  have h17 : ¬ p true 4 6 := fun t => c407 h _x27 h6 h0 _x35 h15 t
  exact c1644 h h2 h13 h5 h4 h14 h16 _x40 h17
theorem c15534 (_x25 : ¬ p true 0 4) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c15530 h t _x25 _x33 _x24 _x39 _x35 _x40 _x38 _x23 _x27 _x31)
  have h1 : ¬ p true 1 4 := fun t => c443 h _x27 _x23 h0 t _x31 _x42
  have h2 : ¬ p true 4 6 := fun t => c407 h _x27 _x22 _x31 _x35 h0 t
  exact c1644 h _x24 _x33 _x38 _x39 _x25 h1 _x40 h2
theorem c15535 (_x42 : p true 5 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 3 := fun t => c351 h _x27 t h0 _x31 _x35 _x36
  have h2 : ¬ p true 3 6 := fun t => c331 h _x27 _x23 _x35 _x31 h0 t
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 2 3 := fun t => c323 h _x27 _x23 t h0 _x31 _x42
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c15534 h t h4 _x42 h1 h2 _x35 _x40 _x38 _x23 _x27 _x22 _x31)
  have h6 : ¬ p true 2 4 := fun t => c475 h _x27 h5 t h3 _x31 _x42
  have h7 : ¬ p true 4 6 := fun t => c409 h h5 _x22 _x31 _x35 _x36 t
  have h8 : ¬ p true 1 4 := fun t => c471 h _x27 h5 t _x31 _x35 _x36
  exact c1642 h h1 h4 _x38 h2 h8 h6 _x40 h7
theorem c15536 (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h _x12 h1 t h2
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 3 6 := fun t => c331 h h4 h2 h9 h6 h1 t
  have h11 : ¬ p true 0 3 := fun t => c351 h h4 t h1 h6 h9 h0
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : ¬ p false 1 3 := fun t => c15533 h t h9 _x16 _x40 _x15 _x4 h2 h4 _x20 _x19 _x12 _x1 _x10 h1
  have h15 : ¬ p true 5 6 := fun t => c15535 h t h9 _x40 h0 h3 h2 h4 h5 h6 _x7
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c672 h h8 h13 _x12 t _x20 h16
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1183 h _x1 h14 t _x10 _x2 h17 _x14 _x15)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1173 h _x1 h14 _x10 t _x2 h17 _x14 _x15)
  exact c578 h h8 h13 h12 h19 h18 _x19
theorem c15537 (_x3 : p false 0 3) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 6 := fun t => c730 h t h2 _x14 _x12 _x16 _x20
  have h4 : ¬ p false 3 6 := fun t => c728 h h2 _x4 _x20 t _x12 _x14
  have h5 : ¬ p false 5 6 := fun t => c676 h _x4 _x3 _x12 _x14 t _x20
  have h6 : ¬ p false 1 3 := fun t => c13130 h _x14 _x12 t _x19 _x3 _x10 _x16 _x4 h2 h4
  exact c1380 h _x1 _x7 h6 _x10 h3 _x15 h4 h5
theorem c15539 (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c6830 h _x35 _x25 _x36 _x38 _x22 t _x23 _x42 _x27 h0)
  have h4 : ¬ p true 3 4 := fun t => c195 h _x27 _x23 h2 h3 t _x39
  have h5 : ¬ p true 4 6 := fun t => c225 h _x24 _x23 _x36 t h3 h0
  have h6 : ¬ p true 2 4 := fun t => c211 h _x27 _x23 t h3 h0 _x39
  exact c1793 h _x25 h6 h4 h5 h1 _x35 _x38 _x42
theorem c15540 (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h _x12 h1 t h2
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c15536 h t _x16 _x40 _x15 _x4 _x2 _x20 _x19 _x12 _x1 _x10 _x7)
  have h11 : ¬ p false 3 6 := fun t => c728 h h8 _x4 _x20 t _x12 h10
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c331 h h4 h2 t h6 h1 h12
  have h14 : ¬ p false 0 3 := fun t => c15537 h t h10 _x16 _x15 _x4 _x20 _x19 _x12 _x1 _x10 _x7
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c345 h h15 h2 h0 t h6 h1
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c15539 h t h16 h15 h13 h12 h0 h3 h2 h4 h5 _x7)
  have h18 : ¬ p true 2 4 := fun t => c255 h h4 h17 t h9 h1 h12
  have h19 : ¬ p true 4 6 := fun t => c193 h h17 h2 h9 h1 h12 t
  have h20 : ¬ p true 3 4 := fun t => c151 h h17 h5 h9 h0 h12 t
  have h21 : ¬ p true 1 4 := fun t => c223 h h17 h2 h0 h12 h1 t
  exact c1788 h h21 h18 h20 h19 h7 h13 h3 h16
theorem c15541 (_x35 : p true 2 5) (_x13 : p false 2 4) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x12 : p false 2 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 3 5 := fun t => c5792 h _x12 h0 t _x23
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c331 h _x27 _x23 _x35 _x31 h0 t
  have h5 : ¬ p true 5 6 := fun t => c15535 h t _x35 _x40 _x36 h1 _x23 _x27 _x22 _x31 _x7
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  exact c708 h h3 _x4 _x13 _x12 h6 h7
theorem c15542 (_x4 : p false 0 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p false 0 2 := fun t => c15528 h t _x20 _x17 _x12 _x1 _x10 _x7
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h _x12 h0 t h2
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h0)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 2 6 := fun t => c726 h h9 _x4 _x20 t _x12 _x17
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c15529 h t _x4 _x20 _x17 _x12 _x1 _x10 _x7
  have h14 : ¬ p false 3 4 := fun t => c15540 h t h13 h11 _x4 h1 _x20 h5 _x12 _x1 _x10 _x7
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c259 h h4 t h15 h0 h10 h12
  have h17 : ¬ p true 2 4 := fun t => c159 h h4 h6 h0 h15 t h12
  have h18 : ¬ p true 4 6 := fun t => c191 h h4 h2 h10 h0 h15 t
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h20 : ¬ p false 0 6 := fun t => c734 h t h9 _x17 _x12 h19 _x20
  have h21 : ¬ p true 2 5 := fun t => c15541 h t h19 h13 h12 _x4 h2 h4 _x12 h6 h7 _x7
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h23 : ¬ p false 3 6 := fun t => c728 h h9 _x4 _x20 t _x12 h22
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h25 : ¬ p true 1 4 := fun t => c195 h h4 h2 h10 t h15 h24
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c10696 h h16 h21 h3 h2 t h12 h24 h18 h6 h17 h8)
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h25)
  have h28 : ¬ p true 0 3 := fun t => c345 h t h2 h12 h26 h7 h0
  have h29 : ¬ p false 1 3 := fun t => c132 h h9 _x4 h27 t _x12 h22
  have h30 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h28)
  have h31 : p false 5 6 := Classical.byContradiction (fun t => c1380 h _x1 _x7 h29 _x10 h20 h11 h23 t)
  exact c676 h _x4 h30 _x12 h22 h31 _x20
theorem c15543 (_x40 : p true 4 5) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 2 6 := fun t => c483 h _x27 h0 _x40 h2 h6 t
  have h8 : ¬ p true 3 6 := fun t => c603 h _x27 h0 _x40 h2 h3 t
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : ¬ p false 0 3 := fun t => c678 h h5 t _x12 h9 _x20 _x19
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c81 h h12 h1 h6 h2 _x40 t
  have h14 : ¬ p true 2 5 := fun t => c109 h h0 h12 h3 h6 t _x40
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  exact c15520 h h15 h16 h9 h10 _x4 _x20 _x2 _x40 _x17 _x12 _x10 _x7
theorem c15544 (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 3 4 := fun t => c259 h h2 _x25 t h1 h0 h3
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 3 5 := fun t => c5792 h _x12 h1 t h6
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p true 0 3 := fun t => c351 h h2 t h1 h9 h12 h3
  have h14 : ¬ p true 5 6 := fun t => c15535 h t h12 _x40 h3 h7 h6 h2 h8 h9 _x7
  have h15 : ¬ p true 1 4 := fun t => c471 h h2 _x25 t h9 h12 h3
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h19 : ¬ p false 2 4 := fun t => c672 h h11 h16 _x12 t _x20 h17
  have h20 : ¬ p false 1 6 := fun t => c564 h h11 h16 h5 h18 t h17
  have h21 : ¬ p false 1 3 := fun t => c552 h h11 h16 t h18 _x20 h17
  exact c1173 h _x1 h21 _x10 h20 _x2 h19 _x14 _x15
theorem c15545 (_x42 : p true 5 6) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 3 4 := fun t => c259 h h2 _x25 t h1 h0 h3
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c730 h t h7 _x14 _x12 h5 _x20
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p true 0 3 := fun t => c345 h t _x23 h3 _x42 h9 h1
  have h11 : ¬ p true 2 4 := fun t => c475 h h2 _x25 t h0 h9 _x42
  have h12 : ¬ p true 1 4 := fun t => c465 h _x25 _x23 h3 _x42 h9 t
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : ¬ p false 3 6 := fun t => c702 h h7 h13 t _x20 h14 _x14
  have h17 : ¬ p false 5 6 := fun t => c672 h h7 h13 _x12 h14 _x20 t
  have h18 : ¬ p false 1 3 := fun t => c110 h h7 h13 t h15 h14 _x14
  exact c1380 h _x1 _x7 h18 _x10 h8 _x15 h16 h17
theorem c15546 (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 3 4 := fun t => c259 h _x27 _x25 t h1 h0 _x36
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h4 : ¬ p true 2 4 := fun t => c255 h _x27 _x25 t h0 h1 _x39
  have h5 : ¬ p true 1 4 := fun t => c223 h _x25 _x23 _x36 _x39 h1 t
  exact c1788 h h5 h4 h2 _x41 h3 _x35 _x38 _x42
theorem c15548 (_x13 : p false 2 4) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 6 := fun t => c730 h t h2 _x14 _x12 _x16 _x20
  have h4 : ¬ p false 0 3 := fun t => c672 h h2 t _x12 _x13 _x20 _x21
  exact c9661 h h4 _x13 _x16 _x36 _x7 _x4 h3 _x18 _x2 _x14 _x12 _x31 _x19 _x20 h0
theorem c15549 (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 3 4 := fun t => c259 h _x27 h2 t h3 h1 _x36
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 3 5 := fun t => c5792 h _x12 h3 t h6
  have h8 : ¬ p true 2 5 := fun t => c351 h _x27 _x24 h3 _x31 t _x36
  have h9 : ¬ p true 4 6 := fun t => c229 h h2 _x24 h3 h1 _x36 t
  have h10 : ¬ p true 3 6 := fun t => c15546 h t h9 h8 _x42 _x36 h2 h7 h6 _x27 _x7
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c15548 h t h11 h0 _x14 h5 _x36 _x4 _x2 _x20 _x19 _x12 _x31 _x7
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c231 h _x27 _x24 h3 t h13 _x36
  have h15 : ¬ p true 1 6 := fun t => c233 h h2 _x24 h3 t _x36 h13
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  exact c834 h h17 h16 h5 _x12 _x14 h0
theorem c15550 (_x35 : p true 2 5) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x12 : p false 2 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c471 h _x27 _x25 t _x31 _x35 _x36
  have h1 : ¬ p true 1 6 := fun t => c479 h _x27 _x25 _x34 _x35 _x31 t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  exact c834 h h3 h2 _x16 _x12 _x14 _x21
theorem c15551 (_x15 : ¬ p false 2 6) (_x40 : ¬ p true 4 5) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h2)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 3 4 := fun t => c259 h h3 h0 t h2 h7 h8
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c15544 h t _x15 _x40 h0 _x2 _x20 _x12 _x1 _x10 _x7)
  have h12 : ¬ p true 5 6 := fun t => c15545 h t h11 _x15 h0 h1 _x20 _x12 _x1 _x10 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p true 0 3 := fun t => c15549 h t h12 h11 h8 _x4 _x2 h3 _x20 _x19 _x12 h4 _x7
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c672 h h6 h15 _x12 t _x20 h13
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c255 h h3 h0 h17 h7 h2 t
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p true 2 5 := fun t => c15550 h t h17 h13 h11 h10 h8 h0 h3 _x12 h4
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c1693 h h14 t h9 h18 h5 h20 _x40 h12)
  have h22 : ¬ p true 1 6 := fun t => c257 h h3 h0 h17 h21 h2 t
  have h23 : ¬ p true 1 4 := fun t => c253 h h3 h0 t h2 h21 h8
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  exact c578 h h6 h15 h19 h24 h25 _x19
theorem c15552 (_x35 : p true 2 5) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x2 : ¬ p false 0 2) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 3 := fun t => c678 h h2 t _x12 _x15 _x20 _x19
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 6 := fun t => c331 h _x27 h5 _x35 _x31 h0 t
  have h8 : ¬ p true 3 4 := fun t => c99 h _x25 h5 _x35 _x31 h0 t
  have h9 : ¬ p true 5 6 := fun t => c347 h _x27 h4 h0 h6 _x35 t
  have h10 : ¬ p true 2 4 := fun t => c113 h _x25 h4 h0 _x31 _x35 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h15 : ¬ p false 0 6 := fun t => c740 h t h2 _x19 h12 _x12 _x15
  exact c9356 h _x15 h13 _x20 h11 h12 _x2 h14 _x12 _x17 h15 _x19
theorem c15553 (_x36 : p true 2 6) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 5 6 := fun t => c345 h _x24 h0 _x36 t _x31 h1
  exact c15549 h _x24 h2 _x14 _x36 _x4 _x2 _x27 _x20 _x19 _x12 _x31 _x7
theorem c15554 (_x42 : p true 5 6) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 2 5 := fun t => c15552 h t _x15 h1 _x2 _x27 _x20 _x19 _x17 _x12 h0 _x7
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c678 h h6 t _x12 _x15 _x20 _x19
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 3 6 := fun t => c317 h h8 h9 h10 h0 _x42 t
  have h12 : ¬ p true 2 4 := fun t => c475 h _x27 h1 t h10 h0 _x42
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : ¬ p false 0 6 := fun t => c734 h t h6 _x17 _x12 h14 _x20
  have h16 : ¬ p false 1 3 := fun t => c15519 h t h14 h7 h15 h3 _x15 _x4 _x20 _x2 _x17 _x10 _x7
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c8103 h h7 _x2 _x10 h14 h15 h16 _x7 _x17 t _x15 h13)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c8137 h h7 h15 h14 _x2 h16 _x10 _x7 _x17 t _x15 h13)
  exact c844 h h18 h17 _x19 _x17 _x12 _x15
theorem c15555 (_x13 : p false 2 4) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 6 := fun t => c740 h t h2 _x19 _x16 _x12 _x15
  have h4 : ¬ p false 0 3 := fun t => c678 h h2 t _x12 _x15 _x20 _x19
  have h5 : ¬ p false 1 3 := fun t => c15519 h t _x13 h4 h3 _x14 _x15 _x4 _x20 _x2 _x17 _x10 _x7
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c9488 h h4 _x10 _x16 t _x13 h3 _x12 _x4 _x21 _x15 _x7 _x2 _x14 _x20)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c881 h _x2 h4 _x4 h3 _x7 h5 t _x10)
  exact c844 h h6 h7 _x19 _x17 _x12 _x15
theorem c15556 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x2 : ¬ p false 0 2) (_x27 : p true 0 6) (_x20 : p false 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15554 h t _x15 _x4 _x2 _x27 _x20 _x19 _x17 _x12 _x10 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 2 5 := fun t => c15552 h t _x15 h3 _x2 _x27 _x20 _x19 _x17 _x12 h2 _x7
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c678 h h8 t _x12 _x15 _x20 _x19
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 6 := fun t => c740 h t h8 _x19 _x16 _x12 _x15
  have h12 : ¬ p false 2 4 := fun t => c15555 h t _x16 h1 h5 _x15 _x4 _x2 _x20 _x19 _x17 _x12 _x10 _x7
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c255 h _x27 h3 h13 h10 h6 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c9478 h h1 t h15 h5 _x2 _x20 _x4 _x7 _x19 _x15 h11 _x12)
  have h17 : ¬ p false 1 3 := fun t => c794 h h16 t _x12 h5 _x19 _x20
  have h18 : ¬ p false 1 4 := fun t => c844 h h16 t _x19 _x17 _x12 _x15
  exact c881 h _x2 h9 _x4 h11 _x7 h17 h18 _x10
theorem c15557 (_x39 : p true 3 6) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 6 := fun t => c15527 h t _x37 _x25 _x39 _x27 _x31 _x7
  have h2 : ¬ p true 1 4 := fun t => c195 h _x27 _x23 h0 t _x37 _x39
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  exact c844 h h3 h4 _x19 _x17 _x12 _x15
theorem c15558 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c12026 h _x1 _x20 _x7 t h2)
  have h7 : ¬ p false 0 2 := fun t => c15528 h t _x20 _x17 _x12 _x1 _x10 _x7
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c5792 h _x12 h2 t h8
  have h10 : ¬ p false 0 4 := fun t => c15542 h t _x20 _x17 _x12 _x1 _x10 _x7
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c15543 h t h10 h7 h6 _x20 h0 _x17 _x12 _x10 _x7
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15551 h t h12 h10 h7 _x20 h0 _x12 _x1 _x10 _x7)
  have h14 : ¬ p false 0 3 := fun t => c678 h h4 t _x12 h13 _x20 h0
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c15552 h t h13 h11 h7 h6 _x20 h0 _x17 _x12 h1 _x7
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p true 2 6 := fun t => c15553 h t h17 h15 h10 h7 h6 _x20 h0 _x12 h1 _x7
  have h19 : ¬ p true 5 6 := fun t => c15554 h t h13 h10 h7 h6 _x20 h0 _x17 _x12 _x10 _x7
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c15556 h t h13 h10 h7 h6 _x20 h0 _x17 _x12 _x10 _x7
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 4 6 := fun t => c191 h h6 h8 h5 h2 h22 t
  have h24 : ¬ p true 3 6 := fun t => c15557 h t h22 h13 h11 h8 h6 h0 _x17 _x12 h1 _x7
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h24)
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c1892 h h3 h16 h9 h12 t h18 h24 h23)
  have h27 : ¬ p true 2 4 := fun t => c245 h h6 h15 h22 t h5 h26
  have h28 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h27)
  have h29 : ¬ p false 0 6 := fun t => c734 h t h4 _x17 _x12 h28 _x20
  have h30 : ¬ p false 1 3 := fun t => c15519 h t h28 h14 h29 h17 h13 h10 _x20 h7 _x17 _x10 _x7
  have h31 : p false 1 4 := Classical.byContradiction (fun t => c8103 h h14 h7 _x10 h28 h29 h30 _x7 _x17 t h13 h25)
  have h32 : p false 1 6 := Classical.byContradiction (fun t => c9478 h h20 t h25 h17 h7 _x20 h10 _x7 h0 h13 h29 _x12)
  exact c844 h h32 h31 h0 _x17 _x12 h13
theorem c15561 (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 3 := fun t => c14046 h _x2 _x17 _x13 _x20 _x19 _x1 _x21 _x12 _x5 _x10 _x15 t _x7
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1379 h _x1 _x7 h0 _x10 t _x15 _x20 _x21)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c1377 h _x1 _x7 h0 _x10 _x15 t _x20 _x21)
  exact c638 h h1 _x2 _x13 _x19 _x17 h2
theorem c15562 (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 0 3 := fun t => c351 h _x27 t h6 h5 _x35 h0
  have h10 : ¬ p true 2 4 := fun t => c407 h _x27 h4 h5 _x35 t h2
  have h11 : ¬ p true 3 4 := fun t => c809 h h5 h6 t h2 h0 _x35
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c15561 h t h13 _x10 _x15 _x7 h8 _x12 h3 _x1 h1 _x17 _x2)
  have h16 : ¬ p false 0 6 := fun t => c622 h t _x2 _x12 h14 h3 h15
  have h17 : ¬ p false 3 6 := fun t => c640 h h12 _x2 h13 h3 h15 t
  have h18 : ¬ p false 1 3 := fun t => c15043 h _x2 h16 h1 h15 _x1 _x15 _x17 h8 h3 h13 h12 t _x7
  exact c1381 h _x1 _x7 h18 _x10 h16 _x15 h17 h1
theorem c15563 (_x13 : p false 2 4) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c15561 h t _x13 _x10 _x15 _x7 h4 _x12 h1 _x1 h0 _x17 _x2)
  have h6 : ¬ p false 0 6 := fun t => c622 h t _x2 _x12 _x16 h1 h5
  have h7 : ¬ p false 3 6 := fun t => c636 h h4 _x2 _x13 _x16 t h5
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c1381 h _x1 _x7 t _x10 h6 _x15 h7 h0)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c1376 h _x1 _x7 t _x10 h6 _x15 h7 h0)
  exact c82 h h4 _x2 _x12 h8 h9 h1
theorem c15564 (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p false 2 4 := fun t => c15563 h t _x16 _x15 _x2 _x17 _x12 _x1 _x10 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c227 h _x27 t h0 h1 h5 h3
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c15562 h t _x15 _x27 _x2 _x17 _x12 _x1 _x10 _x7
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c14050 h h5 h2 _x1 _x4 _x21 h3 _x12 h7 h12 _x10 _x15 _x27 _x16 t _x7
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6411 h _x21 h2 _x7 h12 _x4 _x1 h13 _x10 _x16 h9 t)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c1377 h _x1 _x7 h13 _x10 _x15 t h2 _x21)
  exact c650 h h14 _x2 h9 h10 _x16 h15
theorem c15565 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c15562 h t _x15 _x27 _x2 _x17 _x12 _x1 _x10 _x7
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 2 4 := fun t => c15563 h t _x16 _x15 _x2 _x17 _x12 _x1 _x10 _x7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c227 h _x27 t h5 h8 h10 h3
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c15564 h t _x16 _x15 _x27 _x2 _x4 _x17 _x12 _x1 _x10 _x7)
  have h14 : ¬ p false 0 6 := fun t => c622 h t _x2 _x12 _x16 h4 h13
  have h15 : ¬ p false 3 6 := fun t => c632 h _x4 _x2 _x12 t h13 h4
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c1381 h _x1 _x7 t _x10 h14 _x15 h15 h2)
  exact c13130 h h1 _x12 h16 h4 h12 _x10 _x16 _x4 h7 h15
theorem c15566 (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p false 3 4 := fun t => c15565 h t _x15 _x27 _x2 _x4 _x17 _x12 _x1 _x10 _x7
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c159 h _x27 h3 h4 h10 t h8
  have h12 : ¬ p true 0 3 := fun t => c153 h t h3 h7 h8 h1 h10
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c15561 h t h13 _x10 _x15 _x7 h6 _x12 h2 _x1 h0 _x17 _x2)
  have h16 : ¬ p false 3 6 := fun t => c632 h _x4 _x2 _x12 t h15 h2
  have h17 : ¬ p false 0 6 := fun t => c706 h t _x4 h13 _x12 _x17 h15
  have h18 : ¬ p false 1 3 := fun t => c15043 h _x2 h17 h0 h15 _x1 _x15 _x17 h6 h2 h13 h14 t _x7
  exact c1381 h _x1 _x7 h18 _x10 h17 _x15 h16 h0
theorem c15567 (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c1373 h _x1 _x7 t _x10 _x6 _x18 h0 _x21)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c1378 h _x1 _x7 t _x10 _x6 _x18 h0 _x21)
  exact c82 h h4 _x2 _x12 h6 h5 h1
theorem c15568 (_x27 : p true 0 6) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15566 h t _x27 _x2 _x4 _x17 _x12 _x1 _x10 _x7)
  have h9 : ¬ p false 0 6 := fun t => c724 h t _x4 h2 _x17 _x12 h8
  have h10 : ¬ p false 3 6 := fun t => c660 h _x4 _x2 h8 t _x17 h2
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c15567 h t h10 h9 _x2 _x17 _x12 _x1 _x10 _x7)
  have h13 : ¬ p false 3 4 := fun t => c666 h _x4 _x2 h8 h12 _x17 t
  have h14 : ¬ p false 0 3 := fun t => c680 h _x4 t _x12 h8 h12 h2
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : ¬ p true 4 5 := fun t => c531 h _x27 h3 h4 t h15 h11
  have h18 : ¬ p true 0 2 := fun t => c191 h _x27 t h7 h5 h15 h1
  have h19 : ¬ p true 3 5 := fun t => c527 h _x27 h3 h4 t h15 h1
  have h20 : ¬ p true 2 3 := fun t => c143 h _x27 h3 h7 t h15 h1
  have h21 : ¬ p true 2 4 := fun t => c147 h _x27 h3 h7 t h15 h11
  have h22 : ¬ p true 2 6 := fun t => c153 h h16 h3 h7 t h1 h15
  have h23 : ¬ p true 5 6 := fun t => c537 h h16 h3 h4 t h1 h15
  exact c1543 h h18 h20 h21 h22 h6 h19 h17 h23
theorem c15569 (_x27 : ¬ p true 0 6) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 _x27 h0)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 h0)
  have h5 : ¬ p false 3 4 := fun t => c15513 h t _x4 _x27 _x41 h4 _x17 _x12 _x22 _x31 _x7
  have h6 : ¬ p false 2 6 := fun t => c724 h h2 _x4 _x19 _x17 _x12 t
  have h7 : ¬ p false 3 6 := fun t => c722 h h2 _x4 _x19 h3 _x12 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  exact c779 h _x31 h1 h9 h10 h8 h4
theorem c15570 (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 3 4 := fun t => c191 h _x27 _x23 h2 h1 t h3
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 4 5 := fun t => c435 h _x27 _x23 h2 h6 t h3
  have h8 : ¬ p true 3 5 := fun t => c5792 h _x12 h1 t _x23
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : ¬ p true 2 4 := fun t => c417 h _x23 h9 h6 h12 h3 t
  have h14 : ¬ p true 2 5 := fun t => c15535 h h12 t h7 h0 h8 _x23 _x27 h9 h6 _x7
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : ¬ p false 0 6 := fun t => c732 h t h11 h16 h15 h5 _x18
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c6411 h _x21 _x20 _x7 h11 _x4 _x1 t _x10 h5 h16 h17)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c1374 h _x1 _x7 t _x10 h17 _x15 _x20 _x21)
  exact c132 h h11 _x4 h19 h18 _x12 h16
theorem c15571 (_x34 : p true 2 4) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 3 4 := fun t => c191 h _x27 _x23 h1 h0 t _x41
  have h3 : ¬ p true 4 5 := fun t => c435 h _x27 _x23 h1 _x31 t _x41
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h5 : ¬ p true 0 3 := fun t => c227 h _x27 t h0 h1 _x34 _x41
  have h6 : ¬ p true 2 5 := fun t => c407 h _x27 _x22 _x31 t _x34 _x41
  have h7 : ¬ p true 3 6 := fun t => c165 h _x23 _x22 h0 t _x41 _x34
  have h8 : ¬ p true 2 3 := fun t => c155 h _x27 _x22 h0 t _x34 _x41
  have h9 : ¬ p true 5 6 := fun t => c417 h _x23 _x22 _x31 t _x41 _x34
  exact c1693 h h5 h8 h2 h7 h4 h6 h3 h9
theorem c15572 (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 2 4 := fun t => c15571 h t _x23 _x27 h2 h1 h0 _x7
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c15570 h t _x18 _x15 _x23 _x27 _x4 _x20 _x12 _x1 _x10 _x7)
  exact c708 h h7 _x4 h4 _x12 _x18 h8
theorem c15573 (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c1372 h _x1 _x7 t _x10 _x15 _x18 _x20 _x21)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c1377 h _x1 _x7 t _x10 _x15 _x18 _x20 _x21)
  exact c132 h h2 _x4 h3 h4 _x12 _x14
theorem c15574 (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c15569 h t _x4 h3 h4 _x17 _x12 h1 h0 _x7)
  have h6 : ¬ p false 0 2 := fun t => c15568 h h5 t _x4 _x17 _x12 _x1 _x10 _x7
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c15571 h t h7 h5 h3 h1 h0 _x7
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 4 5 := fun t => c435 h h5 h7 h10 h0 t h3
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h12
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h16 : ¬ p true 2 5 := fun t => c15541 h t h9 h11 h15 _x4 h7 h5 _x12 h1 h0 _x7
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c15572 h t _x15 h7 h5 _x4 h2 _x12 _x1 _x10 _x7
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c15573 h t h18 h17 _x15 _x4 h2 _x12 _x1 _x10 _x7)
  have h20 : ¬ p false 0 6 := fun t => c706 h t _x4 h9 _x12 _x17 h19
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c1381 h _x1 _x7 t _x10 h20 _x15 h18 h2)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c1376 h _x1 _x7 t _x10 h20 _x15 h18 h2)
  exact c132 h h14 _x4 h22 h21 _x12 h17
theorem c15575 (_x4 : p false 0 4) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c15569 h t _x4 h1 h2 _x17 _x12 h3 h4 _x7)
  have h10 : ¬ p false 0 2 := fun t => c15568 h h9 t _x4 _x17 _x12 _x1 _x10 _x7
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c191 h h9 h11 h8 h5 t h1
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p true 2 4 := fun t => c15571 h t h11 h9 h1 h3 h4 _x7
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15574 h t _x4 _x17 _x12 _x1 _x10 _x7)
  have h17 : ¬ p false 3 6 := fun t => c712 h h7 _x4 h15 h16 t _x17
  have h18 : ¬ p false 0 6 := fun t => c736 h t h7 _x17 h13 h15 h16
  have h19 : ¬ p false 5 6 := fun t => c716 h h7 _x4 h13 _x12 h16 t
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c1373 h _x1 _x7 t _x10 h18 h17 h0 h19)
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c1378 h _x1 _x7 t _x10 h18 h17 h0 h19)
  have h23 : ¬ p true 2 5 := fun t => c331 h h9 h11 t h4 h5 h20
  have h24 : ¬ p false 2 5 := fun t => c132 h h7 _x4 h21 h22 _x12 t
  exact c14 h h24 h23
theorem c15576 (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c15575 h t _x17 _x12 _x1 _x10 _x7
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 2 5 := fun t => c15562 h t _x15 _x27 _x2 _x17 _x12 _x1 _x10 _x7
  have h11 : ¬ p true 3 4 := fun t => c259 h _x27 h1 t h6 h8 h9
  have h12 : ¬ p true 4 5 := fun t => c483 h _x27 h1 t h5 h8 h9
  have h13 : ¬ p true 2 3 := fun t => c157 h h1 h4 h6 t h9 h3
  have h14 : ¬ p true 0 3 := fun t => c229 h h1 t h6 h8 h9 h3
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h16 : ¬ p false 2 4 := fun t => c15563 h t h15 _x15 _x2 _x17 _x12 _x1 _x10 _x7
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c475 h _x27 h1 h17 h8 h5 t
  have h19 : ¬ p true 3 6 := fun t => c255 h _x27 h1 h17 h8 h6 t
  exact c1693 h h14 h13 h11 h19 h7 h10 h12 h18
theorem c15577 (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 4 5 := fun t => c555 h _x27 _x24 h0 _x31 t _x41
  have h4 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h0 h2 t _x41
  exact c1543 h _x23 _x33 h4 _x36 h1 _x38 h3 _x42
theorem c15578 (_x3 : p false 0 3) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c11645 h _x18 _x15 _x1 _x3 _x2 _x7 _x19 _x17 t _x5)
  exact c698 h _x5 _x3 _x18 _x15 h0 _x19
theorem c15579 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 4 := fun t => c658 h h3 _x2 _x15 _x18 t _x19
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c191 h _x27 t h4 h1 h6 _x41
  have h8 : ¬ p true 3 5 := fun t => c527 h _x27 h0 _x31 t h6 _x41
  have h9 : ¬ p true 2 3 := fun t => c143 h _x27 h0 h4 t h6 _x41
  have h10 : ¬ p true 2 6 := fun t => c259 h _x27 _x25 h6 h1 h4 t
  have h11 : ¬ p true 5 6 := fun t => c595 h _x27 _x25 h6 h1 _x31 t
  have h12 : ¬ p true 0 3 := fun t => c15577 h t h11 h10 h9 h8 h7 _x27 _x41 _x31 _x7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  exact c15578 h h13 _x18 _x2 _x7 _x15 h3 _x17 _x19 _x1
theorem c15580 (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 6 := fun t => c229 h _x25 _x24 h0 h1 t _x41
  have h3 : ¬ p true 5 6 := fun t => c557 h _x25 _x24 h0 _x31 t _x41
  exact c15577 h _x24 h3 h2 _x33 _x38 _x23 _x27 _x41 _x31 _x7
theorem c15581 (_x2 : p false 0 2) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c15575 h t _x17 _x12 _x1 _x10 _x7
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15576 h t _x2 _x27 _x17 _x12 _x1 _x10 _x7)
  have h11 : ¬ p false 3 6 := fun t => c15579 h t h10 _x2 _x27 h1 h3 h4 _x17 _x1 h6 _x7
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c603 h _x27 h1 t h6 h7 h12
  have h14 : ¬ p true 2 4 := fun t => c255 h _x27 h1 t h9 h7 h12
  have h15 : ¬ p true 0 2 := fun t => c193 h h1 t h9 h7 h12 h3
  have h16 : ¬ p true 2 3 := fun t => c145 h h1 h5 h9 t h12 h3
  have h17 : ¬ p true 3 5 := fun t => c529 h h1 h5 h6 t h12 h3
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h19 : ¬ p true 0 3 := fun t => c15580 h t h17 h16 h15 _x27 h1 h3 h6 _x7
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 0 6 := fun t => c694 h t h20 _x17 h4 h18 h10
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c15567 h t h11 h21 _x2 _x17 _x12 _x1 _x10 _x7)
  have h23 : ¬ p false 3 4 := fun t => c668 h h20 _x2 h10 h22 h4 t
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h25 : ¬ p true 2 6 := fun t => c259 h _x27 h1 h24 h7 h9 t
  have h26 : ¬ p true 5 6 := fun t => c595 h _x27 h1 h24 h7 h6 t
  exact c1543 h h15 h16 h14 h25 h8 h17 h13 h26
theorem c15582 (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 3 := fun t => c157 h _x25 _x22 h0 t _x36 _x41
  have h4 : ¬ p true 0 3 := fun t => c229 h _x25 t h0 h2 _x36 _x41
  have h5 : ¬ p true 2 5 := fun t => c409 h _x25 _x22 _x31 t _x36 _x41
  exact c1693 h h4 h3 _x37 _x39 h1 h5 _x40 _x42
theorem c15583 (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x42 : ¬ p true 5 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c451 h _x27 _x23 _x35 _x31 t _x41
  have h1 : ¬ p true 1 6 := fun t => c453 h _x25 _x23 _x35 _x31 t _x41
  exact c1837 h h0 _x34 _x37 _x40 h1 _x36 _x39 _x42
theorem c15584 (_x27 : p true 0 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c15575 h t _x17 _x12 _x1 _x10 _x7
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 2 := fun t => c15581 h t _x27 _x17 _x12 _x1 _x10 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c435 h _x27 h12 h10 h6 t h3
  have h14 : ¬ p true 3 4 := fun t => c191 h _x27 h12 h10 h7 t h3
  have h15 : ¬ p true 2 4 := fun t => c15571 h t h12 _x27 h3 h5 h6 _x7
  have h16 : ¬ p true 5 6 := fun t => c437 h h1 h12 h10 h6 t h3
  have h17 : ¬ p true 3 6 := fun t => c193 h h1 h12 h10 h7 t h3
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h22 : ¬ p false 0 6 := fun t => c738 h t h9 h4 h19 _x12 h21
  have h23 : ¬ p true 2 6 := fun t => c15582 h t h17 h16 h14 h13 h1 h3 h5 h6 _x7
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h25 : ¬ p false 0 3 := fun t => c698 h h9 t h21 h24 h19 h4
  have h26 : ¬ p true 2 5 := fun t => c15583 h t h23 h17 h16 h15 h14 h13 h12 _x27 h1 h3 h6
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h26)
  have h28 : ¬ p false 1 3 := fun t => c8384 h t h4 h18 h22 h19 h20 h21 h25 _x17 _x12 h24 h11 h27
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c8137 h h25 h22 h19 h11 h28 _x10 _x7 _x17 t h24 h21)
  have h30 : p false 1 4 := Classical.byContradiction (fun t => c881 h h11 h25 h0 h22 _x7 h28 t _x10)
  exact c844 h h29 h30 h4 _x17 _x12 h24
theorem c15585 (_x36 : p true 2 6) (_x2 : p false 0 2) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 5 6 := fun t => c393 h h0 h1 h5 _x36 t _x40
  have h7 : ¬ p true 3 6 := fun t => c819 h _x31 h2 t _x36 _x34 _x40
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p false 3 4 := fun t => c622 h _x6 _x2 _x12 t _x19 h8
  exact c11669 h h8 _x4 _x12 _x20 h10 h9 _x14 _x1 _x3 _x2 _x7 _x13 _x6 h4
theorem c15586 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 6 := fun t => c15584 h t _x17 _x12 _x1 _x10 _x7
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h1 h0)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h0)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h1 h0)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t h1 h0
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h1 h0)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h8 : ¬ p false 0 4 := fun t => c15575 h t _x17 _x12 _x1 _x10 _x7
  have h9 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p true 2 6 := fun t => c15585 h t _x2 h2 h3 h4 h5 h6 h7 h8 h9 h10 _x12 _x1 h11 _x7
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c740 h h7 h13 h10 t _x12 h15
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8022 h h8 h5 t _x1 _x7 _x2 h3 h15 _x10 h16 _x17)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1275 h _x1 _x7 _x10 t h8 h5 h16 h9)
  exact c334 h h7 _x2 h6 _x17 h17 h18
theorem c15587 (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c15522 h t _x17 _x12 _x1 _x10 _x7)
  have h7 : ¬ p false 4 6 := fun t => c15558 h t _x17 _x12 _x1 _x10 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 0 4 := fun t => c15575 h t _x17 _x12 _x1 _x10 _x7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c15584 h t _x17 _x12 _x1 _x10 _x7
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h11 h2)
  have h14 : ¬ p false 2 4 := fun t => c11192 h t h11 h2
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h11 h2)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h11 h2)
  have h17 : ¬ p false 0 2 := fun t => c15586 h t _x17 _x12 _x1 _x10 _x7
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c413 h h18 h0 h1 h15 h8 t
  have h20 : ¬ p true 3 6 := fun t => c193 h h10 h18 h5 h2 t h8
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : ¬ p false 3 4 := fun t => c740 h h12 h4 h6 t _x12 h21
  have h24 : ¬ p false 1 3 := fun t => c12138 h h21 h16 h6 h13 h22 h9 h4 _x10 _x1 h7 _x7 t h12
  exact c1285 h _x1 _x7 h24 _x10 h9 h14 h23 h7
theorem c15588 (_x20 : p false 4 6) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x27 : p true 0 6) (_x12 : p false 2 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c730 h _x6 _x5 _x14 _x12 t _x20
  have h1 : ¬ p false 4 5 := fun t => c674 h _x6 _x3 _x12 _x14 t _x20
  have h2 : ¬ p false 3 6 := fun t => c728 h _x5 _x4 _x20 t _x12 _x14
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  exact c531 h _x27 _x22 _x31 h4 h3 h5
theorem c15589 (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p false 3 5 := fun t => c15587 h t _x12 _x1 _x10 _x7
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h1 t h0)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 2 5 := fun t => c279 h h4 h3 h0 h2 t h5
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 0 3 := fun t => c363 h h4 t h2 h8 h9 h5
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c5792 h _x12 h0 h2 t
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h1 t h0)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c15588 h t _x4 h7 h11 h14 h4 _x12 h3 h8 h16
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c527 h h4 h3 h8 h2 t h18
  have h20 : ¬ p true 4 5 := fun t => c507 h h4 h3 h0 h2 t h18
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h23 : ¬ p false 3 6 := fun t => c650 h h14 h13 h7 h22 h21 t
  have h24 : ¬ p false 5 6 := fun t => c622 h h14 h13 _x12 h21 h22 t
  exact c15573 h h24 h23 h7 _x15 _x4 h17 _x12 _x1 _x10 _x7
theorem c15590 (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p false 3 5 := fun t => c15587 h t _x12 _x1 _x10 _x7
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 0 2 := fun t => c5792 h _x12 h0 h2 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h5 h0 t h1)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h1 t h0)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h1 t h0)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h14 : ¬ p true 2 5 := fun t => c279 h h8 h9 h0 h2 t h13
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c15589 h t _x15 _x12 _x1 _x10 _x7
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c259 h h8 h17 t h0 h5 h13
  have h19 : ¬ p true 4 5 := fun t => c483 h h8 h17 t h10 h5 h13
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h22 : ¬ p false 4 6 := fun t => c730 h h7 h12 h15 _x12 h20 t
  have h23 : ¬ p false 3 6 := fun t => c650 h h7 h4 h15 h21 h20 t
  have h24 : ¬ p false 5 6 := fun t => c622 h h7 h4 _x12 h20 h21 t
  have h25 : ¬ p false 1 3 := fun t => c82 h h12 h4 _x12 t h6 h21
  exact c1377 h _x1 _x7 h25 _x10 _x15 h23 h22 h24
theorem c15591 (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c11418 h _x17 t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 4 6 := fun t => c507 h h1 h3 h0 h2 h4 t
  have h6 : ¬ p true 0 2 := fun t => c5792 h _x12 h0 h2 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h8 h0 t _x17)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c728 h h11 _x4 _x20 _x18 _x12 t
  have h13 : ¬ p false 1 6 := fun t => c208 h _x4 h7 _x12 _x18 t h9
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1327 h _x1 _x7 _x8 h13 h12 _x17 _x19 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : ¬ p true 2 6 := fun t => c279 h h1 h3 h0 h2 h14 t
  have h18 : ¬ p true 3 6 := fun t => c267 h h1 h3 h8 h14 h2 t
  have h19 : ¬ p false 3 4 := fun t => c624 h h11 h7 _x12 t _x20 h15
  have h20 : ¬ p true 0 4 := fun t => c485 h h1 t h4 h14 h8 h16
  have h21 : ¬ p true 0 3 := fun t => c365 h h1 t h2 h14 h8 h16
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c1137 h h6 h21 h20 h10 h17 h18 h5 t)
  exact c503 h h1 h3 h0 h22 h4 h23
theorem c15592 (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c11418 h _x17 t h0)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 3 6 := fun t => c15591 h t _x19 _x20 _x8 _x4 _x17 _x12 _x1 _x7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c531 h h2 h4 _x31 h8 t h10
  have h12 : ¬ p true 2 5 := fun t => c267 h h2 h4 h7 t h3 h10
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  exact c730 h h1 h6 h14 _x12 h13 _x20
theorem c15593 (_x20 : p false 4 6) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p false 3 5 := fun t => c15587 h t _x12 _x1 _x10 _x7
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h1 t h0)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15590 h t _x12 _x1 _x10 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h4 h0 t h1)
  have h6 : ¬ p false 1 3 := fun t => c252 h h2 _x4 h5 t _x12 h3
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h8 : ¬ p true 0 2 := fun t => c5792 h _x12 h0 h7 t
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c15592 h t _x20 h6 _x4 h1 _x12 _x1 h10 _x7)
  have h14 : ¬ p false 3 4 := fun t => c740 h h2 h12 h13 t _x12 h3
  have h15 : ¬ p false 1 6 := fun t => c458 h h12 h9 h3 t h5 h13
  have h16 : ¬ p false 3 6 := fun t => c630 h h12 h9 _x12 t _x20 h13
  have h17 : ¬ p false 0 3 := fun t => c678 h h12 t _x12 h3 _x20 h13
  exact c1223 h _x1 _x7 _x10 h15 h17 h14 h1 h16
theorem c15594 (_x41 : p true 4 6) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x27 : p true 0 6) (_x38 : p true 3 5) (_x12 : p false 2 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c527 h _x27 _x22 _x31 _x38 t _x41
  have h3 : ¬ p true 4 5 := fun t => c507 h _x27 _x22 _x29 _x38 t _x41
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  exact c740 h _x6 h1 h5 h4 _x12 _x15
theorem c15595 (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 3 5 := fun t => c15587 h t _x12 _x1 _x10 _x7
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h3 t h0)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h3 t h0)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15590 h t _x12 _x1 _x10 _x7)
  have h8 : ¬ p true 4 6 := fun t => c15594 h t h7 h6 h5 h4 _x12 h2 h1 h0
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c15593 h h9 t _x12 _x1 _x10 _x7
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h12 h0 t h3)
  have h14 : ¬ p true 0 2 := fun t => c5792 h _x12 h0 h4 t
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c202 h h6 h15 _x12 t h13 h9
  have h17 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h20 : ¬ p true 1 6 := fun t => c605 h h5 h11 h19 h4 h0 t
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 3 4 := fun t => c206 h h6 h15 _x12 t h13 h21
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c1286 h _x1 _x7 h16 _x10 h10 t h22 _x19)
  exact c13089 h h21 h11 h18 h24 h15 h23 h9 h13 h0
theorem c15596 (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 5 := fun t => c15587 h t _x12 _x1 _x10 _x7
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h6 t h2)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h6 t h2)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h5 h2 t h6)
  have h11 : ¬ p true 0 2 := fun t => c5792 h _x12 h2 h7 t
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15590 h t _x12 _x1 _x10 _x7)
  have h14 : ¬ p true 4 6 := fun t => c15594 h t h13 h9 h8 h7 _x12 h0 h1 h2
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c15595 h t _x12 _x1 _x10 _x7)
  have h17 : ¬ p false 3 4 := fun t => c740 h h9 h4 h16 t _x12 h13
  have h18 : ¬ p false 1 6 := fun t => c458 h h4 h12 h13 t h10 h16
  have h19 : ¬ p false 3 6 := fun t => c630 h h4 h12 _x12 t h15 h16
  have h20 : ¬ p false 0 3 := fun t => c678 h h4 t _x12 h13 h15 h16
  exact c1223 h _x1 _x7 _x10 h18 h20 h17 h6 h19
theorem c15597 (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 2 4 := fun t => c411 h _x27 h1 h0 _x40 t h2
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c799 h h0 h5 h7 h2 t _x40
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 h0 h9 h2
  have h11 : ¬ p true 3 5 := fun t => c291 h _x27 h1 h0 t h7 h2
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c642 h h13 _x2 h4 _x20 t _x17
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c531 h _x27 h1 h0 _x40 t h15
  have h17 : ¬ p true 2 5 := fun t => c287 h _x27 h1 h0 t h7 h15
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1793 h h10 h3 h16 h8 h12 h17 h11 t)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h21 : ¬ p true 1 4 := fun t => c801 h t h5 h7 h2 h19 _x40
  have h22 : ¬ p true 0 3 := fun t => c355 h _x27 t h7 h9 h0 h19
  have h23 : ¬ p false 0 6 := fun t => c646 h t _x2 h20 _x17 h18 _x20
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h26 : ¬ p false 1 3 := fun t => c90 h h13 _x2 h4 h24 t _x17
  have h27 : ¬ p false 5 6 := fun t => c656 h h25 _x2 h20 t _x20 h18
  exact c1380 h _x1 _x7 h26 _x10 h23 _x15 h14 h27
theorem c15598 (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 3 5 := fun t => c291 h _x27 h2 h3 t h1 h8
  have h10 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 h3 h7 h8
  have h11 : ¬ p true 2 4 := fun t => c411 h _x27 h2 h3 _x40 t h8
  have h12 : ¬ p true 4 6 := fun t => c799 h h3 h4 h1 h8 t _x40
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h15 : ¬ p false 0 2 := fun t => c15597 h t _x15 _x17 _x40 _x20 _x27 _x1 _x10 _x7
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c69 h h16 h2 h3 _x40 t h1
  have h18 : ¬ p true 5 6 := fun t => c323 h _x27 h16 h1 h4 h3 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c1793 h h10 h11 h17 h12 h5 t h9 h18)
  have h21 : ¬ p true 3 6 := fun t => c331 h _x27 h16 h20 h3 h4 t
  have h22 : ¬ p true 0 3 := fun t => c351 h _x27 t h4 h3 h20 h8
  have h23 : ¬ p true 1 4 := fun t => c399 h _x27 h2 t _x40 h20 h8
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  have h27 : ¬ p false 1 3 := fun t => c588 h h6 h13 h26 t h24 h19
  have h28 : ¬ p false 1 6 := fun t => c592 h h6 h13 h26 t h24 _x17
  have h29 : ¬ p false 2 5 := fun t => c702 h h6 h25 h24 _x20 h14 t
  exact c1174 h _x1 h27 _x10 h28 h15 h0 h29 _x15
theorem c15599 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15598 h t _x17 _x40 _x20 _x27 _x1 _x10 _x7)
  have h1 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 3 4 := fun t => c662 h h7 _x2 h0 _x20 t _x17
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c143 h _x27 h3 h8 h2 h10 t
  have h12 : ¬ p true 3 6 := fun t => c531 h _x27 h3 h4 _x40 h10 t
  have h13 : ¬ p true 5 6 := fun t => c503 h _x27 h3 h5 h10 _x40 t
  have h14 : ¬ p true 0 2 := fun t => c69 h t h3 h4 _x40 h10 h2
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : ¬ p false 2 4 := fun t => c642 h h7 _x2 t _x20 h15 _x17
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c411 h _x27 h3 h4 _x40 h18 t
  have h20 : ¬ p true 0 3 := fun t => c67 h t h3 h4 _x40 h18 h2
  have h21 : ¬ p true 1 6 := fun t => c15107 h h2 h14 h20 t h6 h19 h13 h12 h3 _x27 h10 h8
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : ¬ p true 2 5 := fun t => c3645 h h4 _x40 h8 t h10 h2 h18 h11 h21 h5 h13 h19
  have h24 : ¬ p false 2 5 := fun t => c13408 h _x17 h15 h17 h22 _x20 t _x1 _x40 h16 _x2 _x7 _x10
  exact c14 h h24 h23
theorem c15600 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 3 4 := fun t => c69 h h3 h2 h0 _x40 t h1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c712 h _x5 _x4 t _x15 _x18 _x17
  have h7 : ¬ p false 2 5 := fun t => c720 h _x5 _x4 h5 _x18 _x15 t
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : ¬ p false 1 3 := fun t => c13555 h _x18 _x12 _x4 h6 _x21 _x5 _x2 _x10 _x1 _x15 h5 t
  have h10 : ¬ p true 0 3 := fun t => c67 h t h2 h0 _x40 h8 h1
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c1186 h _x1 h9 t _x10 _x2 _x12 h6 h7)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c1176 h _x1 h9 _x10 t _x2 _x12 h6 h7)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  exact c576 h _x4 h13 _x17 _x21 h12 h11
theorem c15601 (_x17 : p false 3 5) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15598 h t _x17 _x40 _x20 _x27 _x1 _x10 _x7)
  have h9 : ¬ p false 0 2 := fun t => c15599 h t _x17 _x40 _x20 _x27 _x1 _x10 _x7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c435 h _x27 h10 h7 h3 _x40 t
  have h12 : ¬ p true 0 4 := fun t => c85 h t h10 h1 h4 h3 _x40
  have h13 : ¬ p true 3 4 := fun t => c69 h h10 h2 h3 _x40 t h1
  have h14 : ¬ p true 5 6 := fun t => c323 h _x27 h10 h1 h4 h3 t
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 3 6 := fun t => c15600 h t h16 h15 h9 h8 _x17 _x40 h0 _x1 _x10 h6
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c287 h _x27 h2 h3 t h1 h18
  have h20 : ¬ p true 3 5 := fun t => c315 h _x27 h10 h7 h3 t h18
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c1798 h h12 t h13 h11 h5 h19 h20 h14)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c1793 h h12 t h13 h11 h5 h19 h20 h14)
  exact c211 h _x27 h10 h22 h21 h4 h18
theorem c15602 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 0 4 := fun t => c25 h t _x22 h0 _x33 _x38 _x40
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p true 5 6 := fun t => c263 h _x27 _x22 h0 _x33 _x38 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 4 6 := fun t => c507 h _x27 _x22 h5 _x38 _x40 t
  have h7 : ¬ p true 2 6 := fun t => c291 h _x27 _x22 _x31 _x38 _x33 t
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c636 h h9 _x2 t _x16 _x18 h4
  have h11 : ¬ p false 2 5 := fun t => c654 h h2 _x2 t h4 _x18 _x16
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : ¬ p true 0 3 := fun t => c67 h t _x22 _x31 _x40 h12 _x33
  have h15 : ¬ p true 0 2 := fun t => c45 h t _x22 h5 _x38 _x40 h12
  have h16 : ¬ p true 3 6 := fun t => c267 h _x27 _x22 h0 h13 _x38 t
  exact c1137 h h15 h14 h1 h8 h7 h16 h6 h3
theorem c15603 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 0 4 := fun t => c25 h t h1 h0 h2 h3 _x40
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 4 6 := fun t => c507 h _x27 h1 h5 h3 _x40 t
  have h7 : ¬ p true 2 6 := fun t => c291 h _x27 h1 _x31 h3 h2 t
  have h8 : ¬ p true 5 6 := fun t => c263 h _x27 h1 h0 h2 h3 t
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 h5 t _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h5)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h12 : ¬ p false 3 4 := fun t => c15602 h t _x18 _x2 h3 _x40 _x27 h2 h1 _x31 _x7
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c531 h _x27 h1 _x31 _x40 h13 t
  have h15 : ¬ p true 0 2 := fun t => c69 h t h1 _x31 _x40 h13 h2
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c1137 h h15 t h4 h11 h7 h14 h6 h8)
  have h17 : ¬ p true 2 4 := fun t => c29 h h16 h1 h0 t _x40 h3
  have h18 : ¬ p true 2 5 := fun t => c33 h h16 h1 h0 t _x40 h13
  have h19 : ¬ p false 2 5 := fun t => c10616 h _x1 _x12 h9 _x18 _x17 t h17 h10 h5
  exact c14 h h19 h18
theorem c15604 (_x2 : p false 0 2) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c15601 h t _x40 _x20 _x27 _x1 _x10 _x7
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c25 h t h1 h0 h3 h5 _x40
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c263 h _x27 h1 h0 h3 h5 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h4 t h10)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h13 : ¬ p false 3 6 := fun t => c15603 h t _x2 h4 _x40 _x27 h2 _x1 h12 _x7
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c531 h _x27 h1 h12 _x40 t h14
  have h16 : ¬ p true 2 5 := fun t => c287 h _x27 h1 h12 t h3 h14
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  exact c12718 h h9 _x1 h13 _x10 h7 h2 h18 _x2 h17 _x20 _x7 h11
theorem c15605 (_x40 : p true 4 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 5 := fun t => c15601 h t _x40 _x20 _x27 _x1 _x10 _x7
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c263 h _x27 h2 h5 h1 h7 t
  have h9 : ¬ p true 2 6 := fun t => c291 h _x27 h2 h3 h7 h1 t
  have h10 : ¬ p true 0 4 := fun t => c25 h t h2 h5 h1 h7 _x40
  have h11 : ¬ p false 0 2 := fun t => c15604 h t _x40 _x20 _x27 _x1 _x10 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c69 h h12 h2 h3 _x40 t h1
  have h14 : ¬ p true 1 4 := fun t => c57 h h12 h2 t _x40 h7 h1
  have h15 : ¬ p true 2 4 := fun t => c45 h h12 h2 h4 h7 _x40 t
  have h16 : ¬ p true 3 6 := fun t => c315 h _x27 h12 h5 h3 h7 t
  have h17 : ¬ p true 1 6 := fun t => c327 h _x27 h12 h1 h7 h3 t
  exact c1857 h h10 h14 h15 h13 h17 h9 h16 h8
theorem c15606 (_x4 : p false 0 4) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 2 6 := fun t => c662 h h1 _x2 t _x20 _x16 _x17
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p false 2 4 := fun t => c642 h h1 _x2 t _x20 _x18 _x17
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p false 2 5 := fun t => c648 h _x4 _x2 t _x17 _x18 _x20
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c275 h _x27 h6 _x29 h5 h9 t
  have h11 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h7 h9 h3
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c7448 h _x10 h2 h8 h13 _x1 _x12 _x4 _x19 h12 h4 t)
  have h15 : ¬ p false 1 6 := fun t => c564 h h1 h13 _x16 h14 t h12
  have h16 : ¬ p false 1 3 := fun t => c552 h h1 h13 t h14 _x20 h12
  exact c1172 h _x1 h16 _x10 h15 _x12 h4 h8 h2
theorem c15607 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c642 h h2 _x2 t _x20 _x18 _x17
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p false 2 6 := fun t => c662 h h2 _x2 t _x20 _x16 _x17
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p false 0 4 := fun t => c15606 h t _x16 _x18 _x2 _x17 h6 _x20 _x27 h7 _x1 _x10 h0
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c253 h _x27 h12 t h0 h8 h10
  have h14 : ¬ p true 1 6 := fun t => c257 h _x27 h12 h4 h8 h0 t
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 0 3 := fun t => c578 h h2 t _x18 h16 h15 h6
  have h18 : ¬ p false 0 6 := fun t => c616 h t h2 _x17 _x16 h15 h16
  exact c930 h _x1 h17 h11 h18 _x7 h7 h3 h9
theorem c15608 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 2 4 := fun t => c642 h h8 _x2 t _x20 _x18 _x17
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c155 h _x27 h4 h6 h3 h11 t
  have h13 : ¬ p false 3 4 := fun t => c15607 h t _x18 _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c147 h _x27 h4 h9 h11 h14 t
  have h16 : ¬ p true 2 6 := fun t => c159 h _x27 h4 h6 h14 h11 t
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c660 h t _x2 h17 _x18 _x17 h1
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c63 h h19 h4 h5 t h3 h11
  have h21 : ¬ p true 2 5 := fun t => c59 h h19 h4 h5 t h3 h14
  have h22 : ¬ p true 1 6 := fun t => c261 h _x27 h19 h14 h3 h9 t
  exact c1892 h h7 h21 h20 h0 h22 h16 h15 h12
theorem c15609 (_x3 : p false 0 3) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 2 5 := fun t => c287 h _x27 h2 h3 t h1 h4
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h6 t _x20 _x16
  have h11 : ¬ p false 1 3 := fun t => c14068 h h4 _x13 _x20 _x1 _x4 h10 h1 _x3 h9 _x10 _x15 _x27 t _x7
  exact c1380 h _x1 _x7 h11 _x10 _x6 _x15 _x18 h10
theorem c15610 (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 3 5 := fun t => c291 h _x27 h1 h0 t h3 h4
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : ¬ p true 2 5 := fun t => c287 h _x27 h1 h0 t h3 h6
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : ¬ p false 0 3 := fun t => c15609 h t h11 _x4 _x6 _x15 _x16 _x18 _x2 _x20 _x27 _x1 _x10 _x7
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c355 h _x27 h13 h3 h10 h0 t
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c14382 h _x34 t h7 h14 _x25 h9 h13 h4 _x27 _x37 h10)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c1793 h _x25 _x34 _x37 t h9 h7 h5 h14)
  exact c235 h _x27 h13 h3 h10 h15 h16
theorem c15611 (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c662 h h6 _x2 t _x20 _x16 _x17
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c291 h _x27 h1 h0 t h3 h8
  have h10 : ¬ p false 3 6 := fun t => c15608 h t _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c287 h _x27 h1 h0 t h3 h11
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c646 h t _x2 h13 _x17 _x16 _x20
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c15610 h t _x25 _x37 _x4 h14 h7 _x16 h10 _x2 _x20 _x27 _x1 _x10 _x7)
  have h17 : ¬ p true 4 6 := fun t => c155 h _x27 h1 h4 h3 h16 t
  have h18 : ¬ p true 1 4 := fun t => c167 h _x27 h1 t h16 h3 h11
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c1798 h _x25 h18 _x37 h17 h5 h12 h9 t)
  have h21 : ¬ p false 1 3 := fun t => c102 h _x4 _x2 h13 _x17 t h19
  have h22 : ¬ p true 0 3 := fun t => c355 h _x27 t h3 h15 h0 h20
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c1380 h _x1 _x7 h21 _x10 h14 h7 h10 t)
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  exact c656 h h24 _x2 h13 h23 _x20 _x16
theorem c15612 (_x37 : ¬ p true 3 4) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c662 h h6 _x2 t _x20 _x16 _x17
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c291 h _x27 h1 h0 t h3 h8
  have h10 : ¬ p false 3 6 := fun t => c15608 h t _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c287 h _x27 h1 h0 t h3 h11
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c646 h t _x2 h13 _x17 _x16 _x20
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c15611 h t _x37 _x4 _x16 _x2 _x17 _x20 _x27 _x1 _x10 _x7)
  have h17 : ¬ p true 1 4 := fun t => c253 h _x27 h16 t h4 h3 h8
  have h18 : ¬ p true 4 6 := fun t => c157 h h16 h1 h4 h3 h8 t
  have h19 : ¬ p true 2 4 := fun t => c255 h _x27 h16 t h15 h4 h11
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c1788 h h17 h19 _x37 h18 h5 h12 h9 t)
  have h21 : ¬ p true 0 3 := fun t => c14387 h h20 h12 h17 h18 h19 h3 h5 h1 t h8 _x27 _x37 h15
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  exact c15609 h h23 h22 _x4 h14 h7 _x16 h10 _x2 _x20 _x27 _x1 _x10 _x7
theorem c15613 (_x4 : p false 0 4) (_x16 : p false 3 4) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c662 h h6 _x2 t _x20 _x16 _x17
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c291 h _x27 h1 h0 t h3 h8
  have h10 : ¬ p false 3 6 := fun t => c15608 h t _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c287 h _x27 h1 h0 t h3 h11
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c646 h t _x2 h13 _x17 _x16 _x20
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c15612 h t _x4 _x16 _x2 _x17 _x20 _x27 _x1 _x10 _x7)
  have h17 : ¬ p true 4 6 := fun t => c143 h _x27 h1 h15 h3 h16 t
  have h18 : ¬ p true 2 4 := fun t => c147 h _x27 h1 h15 t h16 h11
  have h19 : ¬ p true 0 4 := fun t => c259 h _x27 t h16 h4 h15 h8
  have h20 : ¬ p true 1 4 := fun t => c171 h _x27 h1 t h16 h3 h8
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c1803 h h19 h20 h18 h17 h5 h12 h9 t)
  have h23 : ¬ p false 0 3 := fun t => c15609 h t h21 _x4 h14 h7 _x16 h10 _x2 _x20 _x27 _x1 _x10 _x7
  have h24 : ¬ p true 0 3 := fun t => c355 h _x27 t h3 h15 h0 h22
  exact c3 h h23 h24
theorem c15614 (_x16 : p false 3 4) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 3 6 := fun t => c15608 h t _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c287 h _x27 h2 h3 t h1 h5
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 2 6 := fun t => c662 h h10 _x2 t _x20 _x16 _x17
  have h13 : ¬ p false 0 6 := fun t => c646 h t _x2 h7 _x17 _x16 _x20
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h15 : ¬ p true 3 5 := fun t => c291 h _x27 h2 h3 t h1 h14
  have h16 : ¬ p false 0 4 := fun t => c15613 h t _x16 _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c253 h _x27 h17 t h8 h1 h14
  have h19 : ¬ p true 4 6 := fun t => c157 h h17 h2 h8 h1 h14 t
  have h20 : ¬ p true 3 4 := fun t => c259 h _x27 h17 t h8 h11 h14
  have h21 : ¬ p true 2 4 := fun t => c255 h _x27 h17 t h11 h8 h5
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c1788 h h18 h21 h20 h19 h9 h6 h15 t)
  have h24 : ¬ p true 0 3 := fun t => c14387 h h23 h6 h18 h19 h21 h1 h9 h2 t h14 _x27 h20 h11
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h26 : ¬ p false 1 3 := fun t => c90 h h10 _x2 h25 h22 t _x17
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h24)
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c1380 h _x1 _x7 h26 _x10 h13 h12 h4 t)
  exact c656 h h27 _x2 h7 h28 _x20 _x16
theorem c15615 (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 3 6 := fun t => c15608 h t _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 3 4 := fun t => c15614 h t _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c147 h _x27 h0 h3 t h5 h2
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 4 6 := fun t => c143 h _x27 h0 h3 h9 h5 t
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 2 5 := fun t => c287 h _x27 h0 h11 t h9 h2
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h14
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h17 : ¬ p true 3 5 := fun t => c291 h _x27 h0 h11 t h9 h16
  have h18 : ¬ p true 0 4 := fun t => c259 h _x27 t h5 h14 h3 h16
  have h19 : ¬ p true 1 4 := fun t => c171 h _x27 h0 t h5 h9 h16
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c1803 h h18 h19 h6 h10 h15 h12 h17 t)
  have h22 : ¬ p false 1 3 := fun t => c102 h _x4 _x2 h13 _x17 t h20
  have h23 : ¬ p true 0 3 := fun t => c355 h _x27 t h9 h3 h11 h21
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h25 : ¬ p false 5 6 := fun t => c644 h h24 _x2 h7 _x20 t _x17
  have h26 : ¬ p false 0 6 := fun t => c690 h t h24 _x17 h13 h7 _x20
  exact c1380 h _x1 _x7 h22 _x10 h26 _x15 h1 h25
theorem c15616 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c15614 h t _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h1 : ¬ p false 3 6 := fun t => c15608 h t _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h2 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15615 h t _x4 _x2 _x17 _x20 _x27 _x1 _x10 _x7)
  have h9 : ¬ p false 0 3 := fun t => c664 h t _x2 h8 _x20 h3 _x17
  have h10 : ¬ p false 1 4 := fun t => c11568 h h8 _x4 h4 _x20 t _x1 h9 _x2 _x7 h3 _x17 h7
  exact c1235 h _x1 _x7 h10 _x10 h9 h4 h0 h1
theorem c15617 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 3 6 := fun t => c15608 h t _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c287 h _x27 h4 h5 t h3 h11
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c15614 h t _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c143 h _x27 h4 h9 h3 h15 t
  have h17 : ¬ p true 2 4 := fun t => c147 h _x27 h4 h9 t h15 h11
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 0 4 := fun t => c15616 h t _x2 _x17 _x20 _x27 _x1 _x10 _x7
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c251 h _x27 h20 t h9 h3 h11
  have h22 : ¬ p true 2 6 := fun t => c259 h _x27 h20 h15 h6 h9 t
  have h23 : ¬ p true 5 6 := fun t => c595 h _x27 h20 h15 h6 h5 t
  have h24 : ¬ p true 1 6 := fun t => c15527 h t h15 h20 h11 _x27 h5 _x7
  have h25 : ¬ p false 1 3 := fun t => c14091 h _x2 _x20 _x17 h18 h20 h3 h8 _x27 t h9
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h28 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h29 : ¬ p false 0 6 := fun t => c10697 h h23 h11 h16 h26 _x1 h2 _x17 h13 h17 t h6
  have h30 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  exact c8453 h h29 h2 h25 h26 h1 h10 h19 h14 h27 h28 h30 h18
theorem c15618 (_x3 : p false 0 3) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 5 6 := fun t => c323 h _x27 h5 h4 h1 h2 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c702 h h11 _x3 _x18 _x20 h0 t
  have h13 : ¬ p false 1 3 := fun t => c14101 h _x34 _x1 _x25 h7 h4 _x3 h11 _x10 _x15 _x27 _x37 t _x7
  have h14 : ¬ p false 1 4 := fun t => c10292 h h9 _x10 h13 _x3 _x2 _x1 t _x18 h3 h12 h0 h11
  exact c1184 h _x1 h13 h14 _x10 _x2 h3 h12 _x15
theorem c15619 (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 3 5 := fun t => c291 h _x27 h1 h0 t h3 h4
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 5 6 := fun t => c323 h _x27 h7 h3 h6 h0 t
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 0 3 := fun t => c15618 h t _x25 _x37 _x34 _x15 _x18 _x2 _x20 _x27 _x1 _x10 _x7
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c351 h _x27 h12 h6 h0 t h4
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c14382 h _x34 t h13 h8 _x25 h9 h12 h4 _x27 _x37 h10)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c1793 h _x25 _x34 _x37 t h9 h13 h5 h8)
  exact c225 h h12 h7 h4 h15 h14 h6
theorem c15620 (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 3 5 := fun t => c291 h _x27 h2 h1 t h4 h5
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p false 0 2 := fun t => c15617 h t _x17 _x20 _x27 _x1 _x10 _x7
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c323 h _x27 h9 h4 h7 h1 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c15619 h t _x37 _x34 _x15 _x18 h8 _x20 _x27 _x1 _x10 _x7)
  have h15 : ¬ p true 4 6 := fun t => c157 h h14 h2 h7 h4 h5 t
  have h16 : ¬ p true 1 4 := fun t => c253 h _x27 h14 t h7 h4 h5
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c1788 h h16 _x34 _x37 h15 h12 t h6 h10)
  have h19 : ¬ p false 1 6 := fun t => c592 h h13 _x4 h17 t _x18 _x17
  have h20 : ¬ p false 1 3 := fun t => c588 h h13 _x4 h17 t _x18 h11
  have h21 : ¬ p true 0 3 := fun t => c351 h _x27 t h7 h1 h18 h5
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c1174 h _x1 h20 _x10 h19 h8 h3 t _x15)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  exact c702 h h13 h23 _x18 _x20 h0 h22
theorem c15621 (_x34 : ¬ p true 2 4) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 3 5 := fun t => c291 h _x27 h1 h0 t h3 h4
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p false 0 2 := fun t => c15617 h t _x17 _x20 _x27 _x1 _x10 _x7
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c323 h _x27 h8 h3 h6 h0 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c15620 h t _x34 _x15 _x4 _x18 _x17 _x20 _x27 _x1 _x10 _x7)
  have h16 : ¬ p true 4 6 := fun t => c143 h _x27 h1 h13 h3 h15 t
  have h17 : ¬ p true 0 4 := fun t => c259 h _x27 t h15 h6 h13 h4
  have h18 : ¬ p true 1 4 := fun t => c171 h _x27 h1 t h15 h3 h4
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c1803 h h17 h18 _x34 h16 h11 t h5 h9)
  have h21 : ¬ p false 1 6 := fun t => c592 h h12 _x4 h19 t _x18 _x17
  have h22 : ¬ p false 1 3 := fun t => c588 h h12 _x4 h19 t _x18 h10
  have h23 : ¬ p true 0 3 := fun t => c351 h _x27 t h6 h0 h20 h4
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c1174 h _x1 h22 _x10 h21 h7 h2 t _x15)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  exact c702 h h12 h25 _x18 _x20 h14 h24
theorem c15622 (_x13 : p false 2 4) (_x8 : ¬ p false 1 3) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c702 h _x5 _x3 _x18 _x20 _x13 t
  have h1 : ¬ p false 1 4 := fun t => c10292 h _x19 _x10 _x8 _x3 _x2 _x1 t _x18 _x12 h0 _x13 _x5
  exact c1184 h _x1 _x8 h1 _x10 _x2 _x12 h0 _x15
theorem c15623 (_x3 : p false 0 3) (_x25 : ¬ p true 0 4) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15621 h t _x15 _x4 _x18 _x17 _x20 _x27 _x1 _x10 _x7)
  have h4 : ¬ p true 3 4 := fun t => c159 h _x27 h0 h1 t h3 h2
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p false 0 2 := fun t => c15617 h t _x17 _x20 _x27 _x1 _x10 _x7
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c323 h _x27 h9 h7 h1 h5 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p false 1 3 := fun t => c14098 h _x20 _x25 h11 h7 _x3 h15 _x10 _x15 _x27 h4 t h16
  have h18 : ¬ p false 2 4 := fun t => c15622 h t h17 _x3 _x15 _x18 h8 h13 _x20 h6 _x1 _x10 h15
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c11519 h _x10 _x15 h6 _x20 _x3 _x1 t h8 h13 h18 h15)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1175 h _x1 h17 _x10 t h8 h6 h18 _x15)
  exact c592 h h15 _x4 h19 h20 _x18 _x17
theorem c15624 (_x25 : ¬ p true 0 4) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c15621 h t _x15 _x4 _x18 _x17 _x20 _x27 _x1 _x10 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 3 5 := fun t => c291 h _x27 h2 h1 t h4 h5
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p false 0 2 := fun t => c15617 h t _x17 _x20 _x27 _x1 _x10 _x7
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c323 h _x27 h9 h4 h7 h1 t
  have h11 : ¬ p false 0 3 := fun t => c15623 h t _x25 _x15 _x4 _x18 _x17 _x20 _x27 _x1 _x10 _x7
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c351 h _x27 h12 h7 h1 t h5
  have h14 : ¬ p true 1 4 := fun t => c231 h _x27 h12 h7 t h0 h5
  exact c6830 h h13 _x25 h5 h6 h2 h14 h9 h10 _x27 h7
theorem c15625 (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c15621 h t _x15 _x4 _x18 _x17 _x20 _x27 _x1 _x10 _x7)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c15624 h t _x15 _x4 _x18 _x17 _x20 _x27 _x1 _x10 _x7)
  have h8 : ¬ p true 1 4 := fun t => c253 h _x27 h7 t h2 h1 h5
  have h9 : ¬ p true 1 6 := fun t => c257 h _x27 h7 h6 h1 h2 t
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  exact c592 h h4 _x4 h10 h11 _x18 _x17
theorem c15626 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c712 h _x5 _x4 t _x15 _x18 _x17
  have h1 : ¬ p false 2 5 := fun t => c720 h _x5 _x4 _x16 _x18 _x15 t
  have h2 : ¬ p false 1 3 := fun t => c13555 h _x18 _x12 _x4 h0 _x21 _x5 _x2 _x10 _x1 _x15 _x16 t
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1176 h _x1 h2 _x10 t _x2 _x12 h0 h1)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c1186 h _x1 h2 t _x10 _x2 _x12 h0 h1)
  exact c592 h _x5 _x4 h4 h3 _x18 _x17
theorem c15627 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 0 2 := fun t => c15617 h t _x17 _x20 _x27 _x1 _x10 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c323 h _x27 h5 h3 h0 h1 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15625 h t _x4 _x18 _x17 _x20 _x27 _x1 _x10 _x7)
  have h15 : ¬ p false 2 4 := fun t => c712 h h12 _x4 t h14 _x18 _x17
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c155 h _x27 h10 h0 h3 h16 t
  have h18 : ¬ p false 3 4 := fun t => c15626 h t h14 _x4 _x18 h7 h4 _x17 h2 _x1 _x10 h12
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c147 h _x27 h10 h13 h16 h19 t
  have h21 : ¬ p true 2 6 := fun t => c159 h _x27 h10 h0 h19 h16 t
  have h22 : ¬ p true 1 6 := fun t => c215 h _x27 h5 h16 h19 h0 t
  have h23 : ¬ p true 3 5 := fun t => c65 h h5 h10 h1 t h19 h16
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c1892 h h11 t h23 h8 h22 h21 h20 h17)
  have h26 : ¬ p false 1 4 := fun t => c592 h h12 _x4 t h24 _x18 _x17
  have h27 : ¬ p false 1 3 := fun t => c606 h h12 _x4 _x20 h24 t _x17
  have h28 : ¬ p true 0 3 := fun t => c61 h t h10 h1 h25 h16 h19
  have h29 : p false 2 5 := Classical.byContradiction (fun t => c1186 h _x1 h27 h26 _x10 h4 h2 h15 t)
  have h30 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h28)
  exact c700 h _x4 h30 _x18 h14 h29 h9
theorem c15628 (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 3 5 := fun t => c291 h _x27 h2 h1 t h3 h4
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 5 6 := fun t => c323 h _x27 h6 h3 _x29 h1 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c1788 h _x30 _x34 _x37 _x41 h9 t h5 h7)
  have h13 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h1 h12 h4
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c552 h h10 h14 t h0 _x20 h8
  exact c15622 h h11 h15 h14 _x15 _x18 _x2 _x19 _x20 _x12 _x1 _x10 h10
theorem c15629 (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c15627 h t _x18 _x17 _x20 _x27 _x1 _x10 _x7
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 2 := fun t => c15617 h t _x17 _x20 _x27 _x1 _x10 _x7
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c323 h _x27 h7 h5 h2 h3 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h17 : ¬ p true 4 6 := fun t => c157 h h1 h12 h2 h5 h16 t
  have h18 : ¬ p true 3 4 := fun t => c259 h _x27 h1 t h2 h15 h16
  have h19 : ¬ p true 1 4 := fun t => c253 h _x27 h1 t h2 h5 h16
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c15628 h t h19 h18 h17 _x15 _x18 h6 h11 _x20 _x27 h4 _x1 _x10 h2)
  have h23 : ¬ p true 1 6 := fun t => c257 h _x27 h1 h22 h5 h2 t
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 0 6 := fun t => c616 h t h14 _x17 h20 h21 h24
  have h26 : ¬ p false 0 3 := fun t => c564 h h14 t h20 h21 h24 h9
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c930 h _x1 h26 h0 h25 _x7 h4 t _x15)
  have h28 : p false 2 5 := Classical.byContradiction (fun t => c929 h _x1 h26 h0 h25 _x7 h4 t _x15)
  exact c830 h h24 h21 h27 h28 _x17 _x18
theorem c15630 (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x15 : p false 2 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c1788 h _x30 _x34 _x37 _x41 h2 t _x38 _x42)
  have h6 : ¬ p false 0 3 := fun t => c684 h h3 t h0 h4 _x15 h1
  have h7 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 _x31 h5 _x36
  exact c3 h h6 h7
theorem c15631 (_x36 : p true 2 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 5 := fun t => c291 h _x27 _x22 _x31 t _x33 _x36
  have h6 : ¬ p true 4 6 := fun t => c157 h _x25 _x22 h1 _x33 _x36 t
  have h7 : ¬ p true 3 4 := fun t => c259 h _x27 _x25 t h1 h4 _x36
  have h8 : ¬ p true 1 4 := fun t => c253 h _x27 _x25 t h1 _x33 _x36
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c15630 h t h8 h7 h6 h5 _x36 _x15 _x42 _x27 _x31 h1)
  have h12 : ¬ p true 1 6 := fun t => c257 h _x27 _x25 h11 _x33 h1 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c564 h h3 t h9 h10 h13 h0
  have h15 : ¬ p false 2 5 := fun t => c838 h h13 h10 h9 _x17 t _x15
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  exact c351 h _x27 h16 h1 _x31 h17 _x36
theorem c15632 (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c287 h _x27 _x22 _x31 _x35 _x33 t
  have h1 : ¬ p true 1 4 := fun t => c121 h _x25 _x24 _x33 _x35 _x31 t
  have h2 : ¬ p true 1 6 := fun t => c359 h _x27 _x24 _x33 _x35 _x31 t
  exact c1837 h h1 _x34 _x37 _x40 h2 _x36 h0 _x42
theorem c15633 (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15629 h t _x18 _x17 _x20 _x27 _x1 _x10 _x7)
  have h4 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p false 0 3 := fun t => c698 h h2 t _x18 h3 h6 h5
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 0 2 := fun t => c15617 h t _x17 _x20 _x27 _x1 _x10 _x7
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c323 h _x27 h14 h12 h0 h9 t
  have h16 : ¬ p false 0 4 := fun t => c15627 h t _x18 _x17 _x20 _x27 _x1 _x10 _x7
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c15631 h t h3 h17 h15 _x17 _x27 h12 h10 h9 _x7
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h21 : ¬ p false 0 6 := fun t => c736 h t h2 _x17 h20 h6 h3
  have h22 : ¬ p true 2 5 := fun t => c15632 h t _x37 h8 _x34 h18 h17 h15 h4 _x27 h12 h10 h9
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c9473 h t h19 h21 h20 h6 h16 _x18 h3 _x7 _x17 h13 h23 h5 _x20)
  have h25 : ¬ p false 1 3 := fun t => c15519 h t h6 h7 h21 h23 h3 h16 _x20 h13 _x17 _x10 _x7
  have h26 : ¬ p false 1 4 := fun t => c838 h h24 t h20 _x17 h23 h3
  exact c881 h h13 h7 h16 h21 _x7 h25 h26 _x10
theorem c15634 (_x34 : ¬ p true 2 4) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p false 0 2 := fun t => c15617 h t _x17 _x20 _x27 _x1 _x10 _x7
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c323 h _x27 h6 h3 h4 h0 t
  have h8 : ¬ p false 0 4 := fun t => c15627 h t _x18 _x17 _x20 _x27 _x1 _x10 _x7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15629 h t _x18 _x17 _x20 _x27 _x1 _x10 _x7)
  have h11 : ¬ p true 2 6 := fun t => c15631 h t h10 h9 h7 _x17 _x27 h3 h1 h0 _x7
  have h12 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c15633 h t _x34 _x18 _x17 _x20 _x27 _x1 _x10 _x7)
  have h17 : ¬ p true 4 6 := fun t => c143 h _x27 h1 h14 h3 h16 t
  have h18 : ¬ p true 2 5 := fun t => c59 h h9 h1 h0 t h3 h16
  have h19 : ¬ p true 1 6 := fun t => c261 h _x27 h9 h16 h3 h14 t
  have h20 : ¬ p true 3 5 := fun t => c79 h h9 h6 h14 h0 t h16
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c1892 h h13 h18 h20 h12 h19 h11 t h17)
  have h24 : ¬ p false 1 4 := fun t => c830 h h22 t h15 h21 _x17 _x18
  have h25 : ¬ p true 1 4 := fun t => c251 h _x27 h9 t h14 h3 h23
  exact c9 h h24 h25
theorem c15635 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 0 2 := fun t => c15617 h t _x17 _x20 _x27 _x1 _x10 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c323 h _x27 h5 h3 h0 h1 t
  have h7 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 0 4 := fun t => c15627 h t _x18 _x17 _x20 _x27 _x1 _x10 _x7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15629 h t _x18 _x17 _x20 _x27 _x1 _x10 _x7)
  have h16 : ¬ p true 2 6 := fun t => c15631 h t h15 h14 h6 _x17 _x27 h3 h9 h1 _x7
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c15634 h t _x18 _x17 _x20 _x27 _x1 _x10 _x7)
  have h18 : ¬ p true 4 6 := fun t => c155 h _x27 h9 h0 h3 h17 t
  have h19 : ¬ p true 3 5 := fun t => c63 h h14 h9 h1 t h3 h17
  have h20 : ¬ p true 3 6 := fun t => c255 h _x27 h14 h17 h12 h0 t
  have h21 : ¬ p true 1 6 := fun t => c257 h _x27 h14 h17 h3 h0 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c1892 h h10 t h19 h7 h21 h16 h20 h18)
  have h24 : ¬ p true 3 4 := fun t => c99 h h14 h5 h23 h1 h0 t
  have h25 : ¬ p true 0 3 := fun t => c113 h h14 t h0 h1 h23 h17
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h24)
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h25)
  have h28 : ¬ p false 2 4 := fun t => c698 h h11 h27 _x18 h15 t h8
  have h29 : ¬ p false 2 5 := fun t => c688 h h11 h27 h26 _x20 h15 t
  have h30 : ¬ p false 1 4 := fun t => c578 h h11 h27 _x18 h22 t h8
  have h31 : ¬ p false 1 3 := fun t => c558 h h11 h27 t h22 _x20 h8
  exact c1186 h _x1 h31 h30 _x10 h4 h2 h28 h29
theorem c15636 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c10696 h _x25 _x35 _x38 _x23 _x42 _x36 _x39 t _x22 _x34 h0)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c6830 h _x35 _x25 _x36 _x38 _x22 t _x23 _x42 _x27 _x29)
  exact c203 h _x27 _x23 _x33 _x29 h2 h1
theorem c15637 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 4 6 := fun t => c145 h _x25 _x22 h0 _x33 _x39 t
  exact c15546 h _x39 h1 _x35 _x42 _x36 _x25 _x38 _x23 _x27 _x7
theorem c15638 (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 4 := fun t => c15637 h t _x36 _x38 _x35 _x39 _x42 _x23 _x27 _x33 _x22 _x7
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c6830 h _x35 h1 _x36 _x38 _x22 t _x23 _x42 _x27 h0)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c15636 h h1 t _x36 _x38 _x35 _x39 _x42 _x23 _x27 _x33 _x22 h0)
  exact c211 h _x27 _x23 h3 h2 h0 _x39
theorem c15639 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c15638 h t _x38 _x35 _x39 _x42 _x23 _x27 _x33 _x22 _x7
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 3 := fun t => c692 h h6 t _x17 h2 h1 _x20
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c13572 h _x34 h4 _x39 _x25 _x35 _x38 _x42 h8 _x23 t h5)
  have h10 : ¬ p true 4 6 := fun t => c143 h _x27 _x22 h5 _x33 h9 t
  have h11 : ¬ p true 1 4 := fun t => c195 h _x27 _x23 h5 t h9 _x39
  exact c1803 h _x25 h11 _x34 h10 h4 _x35 _x38 _x42
theorem c15640 (_x34 : ¬ p true 2 4) (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x18 : ¬ p false 3 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 2 6 := fun t => c15638 h t _x38 _x35 h2 _x42 _x23 _x27 h1 h0 _x7
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c15639 h t _x34 _x38 _x35 h2 _x42 _x23 _x17 _x20 _x27 h1 h0 _x7)
  have h13 : ¬ p true 1 4 := fun t => c251 h _x27 h12 t h10 h1 h2
  have h14 : ¬ p true 4 6 := fun t => c145 h h12 h0 h10 h1 h2 t
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c1788 h h13 _x34 t h14 h8 _x35 _x38 _x42)
  have h17 : ¬ p false 1 3 := fun t => c816 h h15 t _x17 h6 h4 h11
  have h18 : ¬ p false 0 6 := fun t => c10697 h _x42 h2 h14 h15 _x1 _x12 _x17 h5 _x34 t h7
  have h19 : ¬ p true 1 6 := fun t => c261 h _x27 h12 h16 h1 h10 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c472 h h9 t h15 h20 h4 h5
  have h22 : ¬ p false 3 4 := fun t => c838 h h20 h15 t _x17 h5 h4
  exact c8452 h _x1 h18 _x12 h17 h15 _x19 _x18 h21 h22 h4 h20
theorem c15641 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 0 2 := fun t => c15617 h t _x17 _x20 _x27 _x1 _x10 _x7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c323 h _x27 h10 h3 h6 h5 t
  have h12 : ¬ p false 3 6 := fun t => c15635 h t _x17 _x20 _x27 _x1 _x10 _x7
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c287 h _x27 h4 h5 t h3 h13
  have h15 : ¬ p true 3 5 := fun t => c315 h _x27 h10 h8 h5 t h13
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c15640 h t h15 h14 h12 h11 h10 _x17 h1 _x20 _x27 h2 _x1 _x7)
  have h17 : ¬ p true 4 6 := fun t => c155 h _x27 h4 h6 h3 h16 t
  have h18 : ¬ p true 0 4 := fun t => c255 h _x27 t h16 h8 h6 h13
  have h19 : ¬ p true 3 4 := fun t => c147 h _x27 h4 h8 h16 t h13
  have h20 : ¬ p true 1 4 := fun t => c167 h _x27 h4 t h16 h3 h13
  exact c1798 h h18 h20 h19 h17 h7 h14 h15 h11
theorem c15642 (_x2 : p false 0 2) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c15641 h t _x20 _x27 _x1 _x10 _x7
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c291 h _x27 h1 h0 h5 h3 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 5 6 := fun t => c263 h _x27 h1 h8 h3 h5 t
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h8 h10 t h4)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h4 t h10)
  have h13 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c458 h h16 _x2 h7 t h11 h14
  have h18 : ¬ p false 3 4 := fun t => c658 h h16 _x2 h7 _x18 t h14
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p false 2 4 := fun t => c10404 h h7 h17 _x10 _x2 _x1 h18 h14 h11 _x7 h2 t h12 h16
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h22 : ¬ p true 0 2 := fun t => c327 h _x27 t h3 h5 h0 h19
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h24 : ¬ p true 3 6 := fun t => c147 h _x27 h1 h8 h23 h21 t
  have h25 : ¬ p true 0 3 := fun t => c245 h _x27 t h21 h23 h8 h19
  exact c15107 h h3 h22 h25 h19 h15 h6 h9 h24 h1 _x27 h21 h8
theorem c15643 (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c7692 h _x42 t _x35 _x33 _x31 _x22 _x32 _x36 _x40 _x25 _x34)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1852 h _x25 t _x34 _x40 _x32 _x36 _x39 _x42)
  exact c101 h _x24 _x23 _x35 _x31 h1 h0
theorem c15644 (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h4 h1 t _x17)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 1 6 := fun t => c327 h _x27 _x23 h7 h6 _x31 t
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c578 h h3 t _x18 h9 h5 h0
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 h4 _x31 h6 t
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 2 6 := fun t => c291 h _x27 h13 _x31 h6 h7 t
  have h15 : ¬ p true 5 6 := fun t => c263 h _x27 h13 h4 h7 h6 t
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h1)
  have h17 : ¬ p false 2 5 := fun t => c10616 h _x1 _x12 h5 _x18 _x17 t _x34 h16 h1
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c15643 h t h18 _x34 h11 h8 h12 _x23 h14 h15 _x40 h7 h13 _x31)
  have h20 : ¬ p true 3 4 := fun t => c79 h h19 _x23 h4 _x31 h6 t
  exact c15632 h h18 h20 h11 _x34 h14 h19 h15 _x40 _x27 h7 h13 _x31
theorem c15645 (_x18 : p false 3 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c15641 h t _x20 _x27 _x1 _x10 _x7
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 2 6 := fun t => c291 h _x27 h1 h0 h5 h3 t
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 5 6 := fun t => c263 h _x27 h1 h7 h3 h5 t
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h7 h9 t h4)
  have h11 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h9
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c15642 h t _x18 _x20 _x27 _x1 _x10 _x7
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c315 h _x27 h16 h7 h0 h5 t
  have h18 : ¬ p true 1 6 := fun t => c327 h _x27 h16 h3 h5 h0 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c578 h h14 t _x18 h19 h10 h12
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c15644 h t h16 _x18 h4 h11 _x27 h2 _x1 h0 _x7)
  have h23 : ¬ p true 0 4 := fun t => c63 h t h1 h0 h5 h3 h22
  have h24 : ¬ p true 3 4 := fun t => c65 h h16 h1 h0 h5 t h22
  have h25 : ¬ p true 1 4 := fun t => c93 h h21 h16 h22 t h0 h5
  exact c1847 h h23 h25 h24 h11 h18 h6 h17 h8
theorem c15646 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 4 5 := fun t => c15605 h t _x20 _x27 _x1 _x10 _x7
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c15641 h t _x20 _x27 _x1 _x10 _x7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h8 t h4)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h5 h4 t h8)
  have h12 : ¬ p true 5 6 := fun t => c263 h _x27 h2 h5 h1 h9 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c15645 h t _x20 _x27 _x1 _x10 _x7
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c287 h _x27 h2 h3 t h1 h15
  have h17 : ¬ p true 0 2 := fun t => c315 h _x27 t h5 h3 h9 h15
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c10640 h h19 h13 _x7 _x20 t h11 _x1 h0 h14 h8 h18 h10)
  exact c454 h h10 h19 h18 h7 h11 h20
theorem c15647 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 4 6 := fun t => c15646 h t _x27 _x1 _x10 _x7
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c155 h _x27 h3 h0 h2 t h5
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 3 4 := fun t => c143 h _x27 h3 h10 h2 t h5
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c636 h h9 _x2 h7 h12 _x18 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c275 h _x27 h3 h0 h2 t h14
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c732 h t h9 h16 h7 h12 _x18
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c15504 h _x18 h7 h12 _x4 h16 h4 t _x2 _x1 _x10 _x7)
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c6411 h h13 h4 _x7 h9 _x4 _x1 t _x10 h12 h16 h17)
  exact c102 h _x4 _x2 h16 _x17 h19 h18
theorem c15648 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 4 6 := fun t => c15646 h t _x27 _x1 _x10 _x7
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c155 h _x27 h3 h0 h2 t h5
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 4 := fun t => c143 h _x27 h3 h8 h2 t h5
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c636 h h13 _x2 h7 h10 _x18 t
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c323 h _x27 t h2 h0 h11 h15
  have h17 : ¬ p true 3 5 := fun t => c263 h _x27 h3 h8 h2 t h15
  have h18 : ¬ p true 2 5 := fun t => c275 h _x27 h3 h0 h2 t h15
  have h19 : ¬ p true 0 3 := fun t => c355 h _x27 t h2 h8 h11 h15
  have h20 : ¬ p false 0 4 := fun t => c15647 h t _x2 _x17 _x18 _x27 _x1 _x10 _x7
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c145 h h21 h3 h8 h2 t h5
  have h23 : ¬ p true 2 6 := fun t => c157 h h21 h3 h0 h2 t h5
  exact c1443 h h16 h6 h18 h23 h19 h9 h17 h22
theorem c15649 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 5 6 := fun t => c323 h _x27 h3 h2 _x29 h1 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 2 6 := fun t => c712 h h8 h9 _x13 t _x18 _x17
  have h11 : ¬ p false 1 6 := fun t => c592 h h8 h9 h0 t _x18 _x17
  have h12 : ¬ p false 1 3 := fun t => c588 h h8 h9 h0 t _x18 h5
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c1174 h _x1 h12 _x10 h11 _x2 _x12 t h10)
  have h15 : ¬ p true 3 5 := fun t => c291 h _x27 h6 h1 t h2 h13
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c6830 h t _x25 h13 h15 h6 _x30 h3 h4 _x27 _x29)
  have h17 : ¬ p false 0 3 := fun t => c704 h h9 t _x18 h5 h14 _x13
  have h18 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h1 h16 h13
  exact c3 h h17 h18
theorem c15650 (_x17 : p false 3 5) (_x18 : p false 3 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 4 6 := fun t => c15646 h t _x27 _x1 _x10 _x7
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c155 h _x27 h3 h0 h2 t h5
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 4 := fun t => c143 h _x27 h3 h8 h2 t h5
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p false 0 2 := fun t => c15648 h t _x17 _x18 _x27 _x1 _x10 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c435 h _x27 h12 h8 h10 t h5
  have h14 : ¬ p true 5 6 := fun t => c323 h _x27 h12 h2 h0 h10 t
  have h15 : ¬ p true 1 4 := fun t => c203 h _x27 h12 h2 h0 t h5
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c15649 h t h15 h11 _x17 _x18 h7 _x27 h1 _x1 _x10 h0)
  have h17 : ¬ p true 3 6 := fun t => c145 h h16 h3 h8 h2 t h5
  have h18 : ¬ p true 2 6 := fun t => c157 h h16 h3 h0 h2 t h5
  have h19 : ¬ p true 1 6 := fun t => c205 h h16 h12 h2 h0 t h5
  exact c1837 h h15 h6 h9 h13 h19 h18 h17 h14
theorem c15651 (_x18 : p false 3 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 4 6 := fun t => c15646 h t _x27 _x1 _x10 _x7
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c155 h _x27 h3 h0 h2 t h5
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 4 := fun t => c143 h _x27 h3 h8 h2 t h5
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c15650 h t _x18 _x27 _x1 _x10 _x7
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c263 h _x27 h3 h8 h2 h15 t
  have h17 : ¬ p true 4 5 := fun t => c507 h _x27 h3 h0 h15 t h5
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p true 0 2 := fun t => c15644 h h6 t _x18 h14 h17 _x27 h1 _x1 h11 _x7
  have h20 : ¬ p false 0 2 := fun t => c636 h h13 t h7 h10 _x18 h18
  exact c2 h h20 h19
theorem c15652 (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x42 : p true 5 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 3 5 := fun t => c263 h _x27 h1 h0 h3 t _x42
  have h5 : ¬ p false 4 6 := fun t => c15646 h t _x27 _x1 _x10 _x7
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p false 3 6 := fun t => c15651 h t _x27 _x1 _x10 _x7
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 0 4 := fun t => c145 h t h1 h0 h3 h8 h6
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 2 5 := fun t => c287 h _x27 h1 h11 t h3 h8
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h15 : ¬ p true 2 4 := fun t => c155 h _x27 h1 h14 h3 t h6
  have h16 : ¬ p true 3 4 := fun t => c143 h _x27 h1 h0 h3 t h6
  have h17 : ¬ p true 0 5 := fun t => c10284 h t h14
  have h18 : ¬ p false 1 3 := fun t => c102 h h10 _x2 h13 _x17 t _x9
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c1381 h _x1 _x7 h18 _x10 t _x15 h7 h5)
  exact c10709 h h16 h18 _x2 _x42 h4 _x15 _x7 h0 h5 h7 h6 _x9 _x1 h3 _x17 h15 h19 h17
theorem c15653 (_x15 : ¬ p false 2 6) (_x42 : p true 5 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 0 3 := fun t => c355 h _x27 t h1 h2 h3 _x42
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 4 6 := fun t => c15646 h t _x27 _x1 _x10 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c15651 h t _x27 _x1 _x10 _x7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c145 h t h6 h2 h1 h10 h8
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p true 2 5 := fun t => c287 h _x27 h6 h3 t h1 h10
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p true 4 5 := fun t => c751 h h3 h2 h1 h10 h8 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h18 : ¬ p true 2 4 := fun t => c155 h _x27 h6 h17 h1 t h8
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h20 : ¬ p true 3 4 := fun t => c143 h _x27 h6 h2 h1 t h8
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h22 : ¬ p true 0 5 := fun t => c10284 h t h17
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h24 : ¬ p false 1 4 := fun t => c15652 h t _x15 _x42 _x2 _x17 _x27 _x1 _x10 _x7
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c8329 h h24 t h7 _x15 h19 h5 h9 h21 h16 _x2 h14 h12)
  exact c12130 h _x42 h5 h24 _x2 h16 h14 h12 h23 h1 _x17 h3 _x1 h8 h2 h25
theorem c15654 (_x42 : p true 5 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 4 6 := fun t => c15646 h t _x27 _x1 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 3 6 := fun t => c15651 h t _x27 _x1 _x10 _x7
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c145 h t h0 h1 h5 h7 h3
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p true 2 5 := fun t => c287 h _x27 h0 h10 t h5 h7
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p true 4 5 := fun t => c751 h h10 h1 h5 h7 h3 t
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h16 : ¬ p true 2 4 := fun t => c155 h _x27 h0 h15 h5 t h3
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p true 3 4 := fun t => c143 h _x27 h0 h1 h5 t h3
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p true 0 5 := fun t => c10284 h t h15
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p true 0 3 := fun t => c355 h _x27 t h5 h1 h10 _x42
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15653 h t _x42 _x2 _x17 _x27 _x1 _x10 _x7)
  have h25 : ¬ p false 5 6 := fun t => c666 h h9 _x2 h24 t _x17 h19
  have h26 : ¬ p false 0 6 := fun t => c736 h t h21 _x17 h19 h17 h24
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c1373 h _x1 _x7 t _x10 h26 h6 h2 h25)
  exact c8337 h h27 h2 _x7 h26 h25 _x1 h23 h6 h19 h14 _x2 h12
theorem c15655 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 4 6 := fun t => c15646 h t _x27 _x1 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 3 6 := fun t => c15651 h t _x27 _x1 _x10 _x7
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c145 h t h0 h1 h5 h7 h3
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h11 : ¬ p true 2 4 := fun t => c155 h _x27 h0 h10 h5 t h3
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p true 3 4 := fun t => c143 h _x27 h0 h1 h5 t h3
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p true 5 6 := fun t => c15654 h t _x2 _x17 _x27 _x1 _x10 _x7
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 0 6 := fun t => c634 h t _x2 h12 h14 _x17 h18
  have h20 : ¬ p false 2 6 := fun t => c666 h h9 _x2 t h18 _x17 h14
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c1381 h _x1 _x7 t _x10 h19 h20 h6 h2)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c1376 h _x1 _x7 t _x10 h19 h20 h6 h2)
  exact c90 h h16 _x2 h12 h22 h21 _x17
theorem c15656 (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 5 6 := fun t => c323 h _x27 _x23 _x33 h0 _x31 t
  have h4 : ¬ p true 1 4 := fun t => c203 h _x27 _x23 _x33 h0 t _x41
  have h5 : ¬ p true 3 5 := fun t => c315 h _x27 _x23 h2 _x31 t _x39
  exact c1808 h _x25 h4 _x34 _x37 h1 _x35 h5 h3
theorem c15657 (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 4 6 := fun t => c15646 h t _x27 _x1 _x10 _x7
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c143 h _x27 h2 h5 h1 t h7
  have h9 : ¬ p true 2 4 := fun t => c155 h _x27 h2 h4 h1 t h7
  have h10 : ¬ p false 3 6 := fun t => c15651 h t _x27 _x1 _x10 _x7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c287 h _x27 h2 h3 t h1 h11
  have h13 : ¬ p true 0 4 := fun t => c145 h t h2 h5 h1 h11 h7
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p true 0 2 := fun t => c15656 h t h13 h12 h11 h9 h8 h7 _x27 h1 h3 _x7
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c15655 h h16 t _x27 _x1 _x10 _x7
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h17 t h4)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c10652 h t h7 _x1 h0 h10 h17 h14 h9 h19 h4)
  exact c263 h _x27 h2 h5 h1 h18 h20
theorem c15658 (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c15657 h t _x1 _x10 _x7
  have h3 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h2 h1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h2 h1)
  have h8 : ¬ p true 5 6 := fun t => c793 h h0 h1 h6 h7 h4 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h1)
  have h11 : ¬ p true 2 6 := fun t => c799 h h0 h1 h6 t h4 h10
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 3 6 := fun t => c751 h h0 h13 h6 t h4 h10
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h1)
  have h17 : ¬ p false 2 4 := fun t => c11192 h t h2 h1
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h2 h1)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h1)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h21 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : ¬ p false 4 5 := fun t => c15578 h h16 h15 _x2 _x7 h12 h22 h18 t _x1
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c15514 h t h17 h20 h3 _x2 h23 h18 _x1 _x10 _x7)
  have h25 : ¬ p false 0 4 := fun t => c718 h h20 t h24 h18 h19 h12
  have h26 : ¬ p false 1 3 := fun t => c12196 h _x2 h9 h23 h24 h25 h19 h18 _x10 _x1 h3 _x7 t h20
  exact c1284 h _x1 _x7 h26 _x10 h25 h17 h23 h3
theorem c15659 (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 2 3 := fun t => c15596 h t _x1 _x10 _x7
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c15657 h t _x1 _x10 _x7
  have h8 : ¬ p false 4 6 := fun t => c12026 h _x1 t _x7 h7 h1
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h7 h1)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h7 h1)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h7 h1)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h13 : ¬ p true 3 6 := fun t => c751 h h0 h4 h6 t h12 h10
  have h14 : ¬ p true 2 6 := fun t => c799 h h0 h1 h6 t h12 h10
  have h15 : ¬ p true 5 6 := fun t => c793 h h0 h1 h6 h11 h12 t
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : ¬ p false 0 2 := fun t => c15658 h t _x1 _x10 _x7
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p false 0 4 := fun t => c15600 h h16 h18 t h19 h17 h9 h10 h5 _x1 _x10 h3
  have h22 : ¬ p true 0 4 := fun t => c85 h t h20 h6 h1 h0 h10
  exact c4 h h21 h22
theorem c15660 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 0 3 := fun t => c15111 h _x42 _x31 _x2 _x40 _x34 t _x27 h1
  have h3 : ¬ p true 0 3 := fun t => c551 h _x27 t h0 _x30 _x40 _x42
  exact c3 h h2 h3
end A5.SevenCert
