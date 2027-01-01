import A5Seven037
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c8514 (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c8509 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 5 6 := fun t => c673 h _x26 h4 _x33 h3 _x41 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p true 0 6 := fun t => c735 h t _x26 _x38 _x33 h3 _x41
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c8512 h t _x38 _x40 _x3 _x33 _x41 _x26 _x29)
  have h12 : ¬ p true 1 4 := fun t => c91 h _x26 h11 h3 t _x29 _x38
  have h13 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h11
  have h14 : ¬ p true 3 6 := fun t => c643 h _x26 h11 h3 _x41 t _x38
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p true 0 4 := fun t => c8513 h t h14 h13 h12 _x38 h2 h5 _x33 _x41 _x26 _x29
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c1849 h h17 h12 t _x40 h9 h0 h14 h5)
  have h20 : ¬ p false 3 5 := fun t => c590 h h10 h18 h15 h8 t h16
  have h21 : ¬ p false 1 3 := fun t => c602 h h10 h18 h2 h8 t h16
  have h22 : ¬ p true 2 6 := fun t => c663 h _x26 h11 t _x41 h19 _x38
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h24 : ¬ p false 0 2 := fun t => c460 h h18 t h23 h1 h8 h2
  have h25 : ¬ p false 1 2 := fun t => c482 h h10 h18 h2 h8 t h23
  have h26 : ¬ p false 2 5 := fun t => c8388 h h23 h20 t h2 h18 h8 _x29
  have h27 : p true 1 2 := Classical.byContradiction (fun t => c7 h h25 t)
  have h28 : ¬ p true 0 1 := fun t => c27 h _x26 t h27 h3 h19 _x38
  have h29 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h28)
  have h30 : ¬ p false 2 4 := fun t => c414 h h18 h29 h8 h6 h23 t
  have h31 : ¬ p false 3 4 := fun t => c530 h h10 h29 h8 h2 t h16
  exact c1436 h h24 h25 h30 h26 _x3 h21 h31 h20
theorem c8515 (_x9 : p false 1 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c590 h _x6 _x4 _x9 _x10 _x17 t
  have h1 : ¬ p false 2 5 := fun t => c470 h _x6 _x4 _x9 _x10 t _x15
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  exact c703 h _x26 _x24 h2 _x41 _x34 h3
theorem c8516 (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c227 h t _x24 _x29 _x28 _x34 _x41
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c8515 h t h5 h0 _x4 h1 _x24 _x34 h3 _x41 _x26
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c111 h _x26 _x24 _x29 h7 _x34 t
  have h9 : ¬ p true 3 6 := fun t => c197 h _x24 _x23 _x28 h7 _x41 t
  exact c1891 h h2 h8 _x38 _x40 h4 _x32 _x36 h9
theorem c8517 (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 5 6 := fun t => c673 h _x26 _x24 _x33 h1 _x41 t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p true 1 2 := fun t => c8516 h t _x36 _x4 _x23 _x38 _x32 _x40 _x24 h1 _x41 _x26 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c482 h t _x4 h0 h5 h8 h6
  have h10 : ¬ p false 0 1 := fun t => c392 h _x4 t h8 h6 h3 h0
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  exact c155 h h11 h12 _x29 _x33 h1 _x41
theorem c8518 (_x15 : p false 2 6) (_x9 : p false 1 4) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 5 6 := fun t => c673 h _x26 _x24 _x33 h0 _x41 t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c8515 h _x9 t _x15 _x4 _x17 _x24 h0 h4 _x41 _x26
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 1 2 := fun t => c227 h h6 _x24 _x29 t h0 _x41
  have h8 : ¬ p true 0 1 := fun t => c155 h h6 t _x29 _x33 h0 _x41
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  exact c392 h _x4 h10 h9 _x15 h2 _x19
theorem c8519 (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x4 : p false 0 4) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h4 : ¬ p true 5 6 := fun t => c673 h _x26 _x24 _x33 h3 _x41 t
  have h5 : ¬ p true 1 2 := fun t => c227 h _x27 _x24 _x29 t h3 _x41
  have h6 : ¬ p true 0 1 := fun t => c155 h _x27 t _x29 _x33 h3 _x41
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c1347 h h6 h5 _x30 _x32 t _x38 _x40 h4)
  have h9 : ¬ p false 3 6 := fun t => c540 h _x4 h7 h1 t h0 h2
  have h10 : ¬ p true 3 6 := fun t => c703 h _x26 _x24 t _x41 h3 h8
  exact c18 h h9 h10
theorem c8520 (_x25 : ¬ p true 0 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c8514 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c8509 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 5 6 := fun t => c673 h _x26 h6 _x33 h5 _x41 t
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c8517 h t h10 _x23 h0 h2 _x40 h6 _x33 _x41 _x26 _x29)
  have h12 : ¬ p true 1 4 := fun t => c225 h h6 _x23 h11 _x41 t _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c8518 h t h13 h10 h1 h4 h6 _x33 _x41 _x26 _x29
  have h15 : ¬ p true 0 6 := fun t => c8519 h t h12 h10 h0 h2 _x40 h6 _x33 _x41 _x26 _x29
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h15)
  have h17 : ¬ p true 2 5 := fun t => c8510 h t h11 _x25 h15 h2 _x40 h7 h6 h5 _x41 _x26 _x29
  have h18 : ¬ p false 1 3 := fun t => c604 h h16 h10 h4 h1 t h3
  have h19 : ¬ p false 3 4 := fun t => c598 h h16 h10 t h1 h9 h3
  have h20 : ¬ p false 3 6 := fun t => c590 h h16 h10 h13 h9 h1 t
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h22 : ¬ p false 0 2 := fun t => c454 h h16 t h21 h4 h13 h3
  have h23 : ¬ p false 1 2 := fun t => c484 h h16 h10 h4 h21 t h3
  have h24 : ¬ p false 2 4 := fun t => c478 h h16 h10 t h21 h9 h3
  exact c1430 h h22 h23 h24 h14 _x3 h18 h19 h20
theorem c8521 (_x4 : p false 0 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h4 : ¬ p true 5 6 := fun t => c673 h _x26 _x24 _x33 h3 _x41 t
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c8517 h t _x4 _x23 _x38 _x32 _x40 _x24 _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 0 1 := fun t => c157 h _x25 t _x29 _x33 h5 _x41
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c8458 h t _x38 h5 h6 _x25 h4 _x23 _x32 _x33 _x41 _x26 _x29
  have h9 : ¬ p false 3 6 := fun t => c540 h _x4 h7 h1 t h0 h2
  exact c18 h h9 h8
theorem c8522 (_x36 : p true 2 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 1 6 := fun t => c8509 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h2 : ¬ p true 3 5 := fun t => c8514 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c8520 h t _x23 _x40 _x3 _x33 _x41 _x26 _x29)
  have h4 : ¬ p false 0 4 := fun t => c8521 h t h3 _x23 h2 h1 _x40 h0 _x33 _x41 _x26 _x29
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h9 : ¬ p true 5 6 := fun t => c673 h _x26 h0 _x33 h8 _x41 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 0 1 := fun t => c157 h h3 t _x29 _x33 _x36 _x41
  have h12 : ¬ p true 1 4 := fun t => c225 h h0 _x23 _x36 _x41 t _x29
  have h13 : ¬ p true 1 2 := fun t => c229 h h3 h0 _x29 t _x36 _x41
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h15 : ¬ p true 3 6 := fun t => c8458 h t h2 _x36 h11 h3 h9 _x23 h1 _x33 _x41 _x26 _x29
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c1347 h h11 h13 h12 h1 t h2 _x40 h9)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h20 : ¬ p true 3 4 := fun t => c689 h _x26 h0 t _x41 _x36 h18
  have h21 : ¬ p false 2 3 := fun t => c752 h h16 h17 t h19 h10 h7
  have h22 : ¬ p false 2 6 := fun t => c780 h h16 h17 t h19 h5 h7
  have h23 : ¬ p false 0 6 := fun t => c518 h t h14 h16 h7 h5 h19
  have h24 : ¬ p false 2 4 := fun t => c758 h h6 h17 t h7 h5 h19
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h26 : ¬ p false 2 5 := fun t => c774 h h16 h17 t h10 h19 h25
  have h27 : ¬ p false 0 5 := fun t => c516 h t h14 h16 h25 h19 h10
  exact c912 h _x3 h4 h27 h23 h21 h24 h26 h22
theorem c8523 (_x27 : p true 0 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c227 h _x27 _x24 _x29 t _x34 _x41
  have h1 : ¬ p true 1 4 := fun t => c203 h _x27 _x23 _x33 _x29 t _x41
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c780 h h3 h2 _x15 _x18 _x17 _x19
theorem c8524 (_x1 : p false 0 1) (_x27 : ¬ p true 0 6) (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : ¬ p false 1 4 := fun t => c518 h h0 _x1 t h2 h1 _x18
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c111 h _x26 _x24 _x29 h5 _x34 t
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c1891 h h3 h6 _x38 _x40 _x27 _x32 _x36 t)
  have h9 : ¬ p false 1 2 := fun t => c266 h h0 _x1 t h7 h1 _x18
  have h10 : ¬ p true 1 2 := fun t => c193 h _x25 _x23 t _x29 h8 _x41
  exact c7 h h9 h10
theorem c8525 (_x18 : p false 3 6) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c8522 h t _x23 _x40 _x3 _x33 _x41 _x26 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 1 6 := fun t => c8509 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h4 : ¬ p true 3 5 := fun t => c8514 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c8520 h t _x23 _x40 _x3 _x33 _x41 _x26 _x29)
  have h6 : ¬ p false 0 4 := fun t => c8521 h t h5 _x23 h4 h3 _x40 h2 _x33 _x41 _x26 _x29
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h10 : ¬ p true 5 6 := fun t => c673 h _x26 h2 _x33 h9 _x41 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p true 0 6 := fun t => c8523 h t _x18 h1 _x23 h7 h8 h2 h9 _x33 _x41 _x29
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c8524 h t h14 _x18 h0 h5 _x23 h4 h3 _x40 h2 h9 _x41 _x26 _x29
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c165 h _x23 h17 _x29 t _x41 h9
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c1891 h h12 t h4 _x40 h14 h3 h0 h18)
  have h20 : ¬ p true 3 4 := fun t => c39 h _x26 h17 _x29 t h9 h19
  have h21 : ¬ p true 1 4 := fun t => c111 h _x26 h2 _x29 t h9 h19
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h23 : ¬ p false 2 4 := fun t => c8429 h h7 _x23 h3 h11 h5 h20 t _x33 _x41 _x26 _x29
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h25 : ¬ p false 2 5 := fun t => c840 h h13 h24 h22 _x18 h1 t
  have h26 : ¬ p false 1 2 := fun t => c786 h h24 t h1 h11 h7 h22
  have h27 : ¬ p false 0 5 := fun t => c612 h h15 t h13 h24 h22 _x18
  exact c6900 h h26 _x3 h27 h24 h13 h23 h11 h25 h6 h16 h22
theorem c8526 (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c8514 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c8509 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 5 6 := fun t => c673 h _x26 h6 _x33 h5 _x41 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c8520 h t _x23 _x40 _x3 _x33 _x41 _x26 _x29)
  have h12 : ¬ p false 0 4 := fun t => c8521 h t h11 _x23 h0 h2 _x40 h6 _x33 _x41 _x26 _x29
  have h13 : ¬ p true 2 6 := fun t => c8522 h t _x23 _x40 _x3 _x33 _x41 _x26 _x29
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c8525 h t _x23 _x40 _x3 _x33 _x41 _x26 _x29
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c703 h _x26 h6 h16 _x41 h5 t
  have h18 : ¬ p true 0 1 := fun t => c165 h _x23 t _x29 h16 _x41 h5
  have h19 : ¬ p true 1 2 := fun t => c193 h h11 _x23 t _x29 h16 _x41
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c1347 h h18 h19 t h2 h17 h0 _x40 h7)
  have h24 : ¬ p false 2 4 := fun t => c8457 h h14 h20 h1 h21 h8 _x23 h3 t _x33 _x41 _x26 _x29
  have h25 : ¬ p true 0 6 := fun t => c203 h t _x23 _x33 _x29 h23 _x41
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h25)
  have h27 : ¬ p false 2 3 := fun t => c290 h h26 h21 h10 h1 t h14
  have h28 : ¬ p false 1 4 := fun t => c398 h h26 h21 t h4 h20 h14
  have h29 : ¬ p false 4 6 := fun t => c386 h h26 h21 h22 h20 h4 t
  have h30 : ¬ p false 1 3 := fun t => c278 h h26 h21 t h1 h20 h14
  exact c1630 h _x3 h30 h27 h15 h12 h28 h24 h29
theorem c8527 (_x6 : p false 0 6) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p false 0 4 := fun t => c460 h t _x2 _x15 _x11 _x10 _x19
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p false 2 4 := fun t => c446 h _x6 _x2 t _x19 _x10 _x11
  have h4 : ¬ p false 2 3 := fun t => c326 h _x6 _x2 t _x17 _x10 _x11
  have h5 : ¬ p false 1 4 := fun t => c454 h _x6 _x2 _x14 _x19 t _x11
  have h6 : ¬ p false 1 3 := fun t => c334 h _x6 _x2 _x14 _x17 t _x11
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c1630 h _x3 h6 h4 _x18 h1 h5 h3 t)
  have h8 : ¬ p false 0 1 := fun t => c412 h _x2 t _x10 _x19 h7 _x15
  have h9 : ¬ p false 1 2 := fun t => c434 h _x6 _x2 t _x10 _x19 h7
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  exact c145 h h2 h10 h11 _x33 h0 _x41
theorem c8528 (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 2 := fun t => c8526 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p true 1 6 := fun t => c8509 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c460 h t h2 _x15 h6 h4 h0
  have h8 : ¬ p true 3 5 := fun t => c8514 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : ¬ p true 5 6 := fun t => c673 h _x26 h11 _x33 h10 _x41 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h15 : ¬ p true 2 5 := fun t => c703 h _x26 h11 h14 _x41 h10 t
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c8527 h t h16 _x18 _x15 h2 h9 h6 h0 _x3 _x33 h4 _x41
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c155 h h18 t _x29 _x33 h10 _x41
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h21 : ¬ p false 1 4 := fun t => c400 h h2 h20 t h0 h13 _x15
  have h22 : ¬ p false 2 4 := fun t => c428 h h2 h20 h6 h13 h0 t
  have h23 : ¬ p false 4 6 := fun t => c412 h h2 h20 h4 h0 t _x15
  have h24 : ¬ p false 2 3 := fun t => c308 h h2 h20 h6 h13 h9 t
  have h25 : ¬ p false 1 3 := fun t => c280 h h2 h20 t h9 h13 _x15
  exact c1630 h _x3 h25 h24 _x18 h7 h21 h22 h23
theorem c8529 (_x36 : ¬ p true 2 6) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c8526 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c8514 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c8509 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 5 6 := fun t => c673 h _x26 h8 _x33 h7 _x41 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : ¬ p false 0 4 := fun t => c460 h t h1 h13 h5 h12 h6
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c8528 h t h13 _x40 _x3 _x33 _x41 _x26 _x29)
  have h17 : ¬ p false 0 1 := fun t => c292 h h1 t h12 h3 h16 h13
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h19 : ¬ p true 0 6 := fun t => c155 h t h18 _x29 _x33 h7 _x41
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h21 : ¬ p false 1 2 := fun t => c314 h h20 h1 t h12 h3 h16
  have h22 : ¬ p false 2 4 := fun t => c446 h h20 h1 t h6 h12 h5
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c7 h h21 t)
  have h24 : ¬ p true 3 6 := fun t => c145 h h15 h18 h23 _x33 t _x41
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c1891 h h11 t h2 _x40 h19 h4 _x36 h24)
  have h26 : ¬ p true 3 4 := fun t => c39 h _x26 h18 _x29 t h7 h25
  have h27 : ¬ p true 1 4 := fun t => c111 h _x26 h8 _x29 t h7 h25
  have h28 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h26)
  have h29 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h27)
  have h30 : ¬ p false 2 5 := fun t => c840 h h12 h29 h28 h16 h13 t
  have h31 : ¬ p false 0 5 := fun t => c612 h h20 t h12 h29 h28 h16
  exact c6900 h h21 _x3 h31 h29 h12 h22 h10 h30 h14 h17 h28
theorem c8530 (_x6 : p false 0 6) (_x18 : p false 3 6) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : ¬ p false 1 2 := fun t => c314 h _x6 h0 t h2 h1 _x18
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c227 h t _x24 _x29 h4 _x34 _x41
  have h6 : ¬ p true 0 4 := fun t => c229 h t _x24 _x29 h4 _x36 _x41
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1098 h t _x23 h6 h5 _x31 _x38 _x40 _x42)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : ¬ p true 1 4 := fun t => c175 h _x24 h7 t _x41 _x36 _x33
  have h10 : ¬ p false 1 4 := fun t => c590 h _x6 h8 t h2 h1 _x18
  exact c9 h h10 h9
theorem c8531 (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c8529 h t _x40 _x3 _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 0 2 := fun t => c8526 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 3 5 := fun t => c8514 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p true 1 6 := fun t => c8509 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p true 5 6 := fun t => c673 h _x26 h9 _x33 h8 _x41 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c8530 h t _x18 h0 h1 h3 _x40 h10 h9 h8 _x33 h12 _x41 _x29
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c227 h h15 h9 _x29 t h8 _x41
  have h17 : ¬ p true 0 1 := fun t => c155 h h15 t _x29 _x33 h8 _x41
  have h18 : ¬ p true 1 4 := fun t => c231 h h15 h9 _x29 t h8 h0
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h22 : ¬ p false 0 4 := fun t => c8519 h h15 h18 t h3 h5 _x40 h9 _x33 _x41 _x26 _x29
  have h23 : ¬ p false 2 3 := fun t => c752 h h21 h19 t _x18 h11 h7
  have h24 : ¬ p false 2 4 := fun t => c758 h h6 h19 t h7 h4 _x18
  have h25 : ¬ p false 0 5 := fun t => c318 h t h2 h19 h6 _x18 h4
  have h26 : ¬ p false 2 6 := fun t => c292 h h2 h20 h13 h4 _x18 t
  have h27 : ¬ p false 2 5 := fun t => c304 h h2 h20 h6 _x18 h4 t
  exact c912 h _x3 h22 h25 h14 h23 h24 h27 h26
theorem c8532 (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c227 h _x27 _x24 _x29 t _x34 _x41
  have h1 : ¬ p true 0 1 := fun t => c155 h _x27 t _x29 _x33 _x34 _x41
  have h2 : ¬ p true 1 4 := fun t => c231 h _x27 _x24 _x29 t _x34 _x36
  exact c1347 h h1 h0 h2 _x32 _x35 _x38 _x40 _x42
theorem c8533 (_x40 : ¬ p true 4 5) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 5 6 := fun t => c673 h _x26 h1 _x33 h0 _x41 t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p true 1 6 := fun t => c8509 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p true 3 5 := fun t => c8514 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p true 0 2 := fun t => c8526 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c8529 h t _x40 _x3 _x33 _x41 _x26 _x29)
  have h14 : ¬ p false 3 6 := fun t => c8531 h t _x40 _x3 _x33 _x41 _x26 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c703 h _x26 h1 h15 _x41 h0 t
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p true 0 6 := fun t => c8532 h t h16 h13 h9 h7 _x40 h2 h1 h0 _x33 _x41 _x29
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c446 h h19 h12 t h6 h5 h8
  have h21 : ¬ p false 2 3 := fun t => c326 h h19 h12 t h10 h5 h8
  have h22 : ¬ p false 1 4 := fun t => c454 h h19 h12 h17 h6 t h8
  have h23 : ¬ p false 1 3 := fun t => c334 h h19 h12 h17 h10 t h8
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h25 : ¬ p true 0 1 := fun t => c169 h h1 t h24 h0 h13 h15
  have h26 : ¬ p true 1 2 := fun t => c7394 h h13 h4 h11 h2 _x40 h1 h16 _x29 t h24 h15 h0
  have h27 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h25)
  have h28 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h26)
  have h29 : ¬ p false 4 6 := fun t => c424 h h12 h27 h8 t h6 h17
  have h30 : ¬ p false 0 4 := fun t => c440 h t h12 h28 h8 h3 h6
  exact c1630 h _x3 h23 h21 h14 h30 h22 h20 h29
theorem c8534 (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x8 : ¬ p false 1 3) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1627 h _x3 _x8 _x12 _x18 _x9 _x13 _x19 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c1631 h _x3 _x8 _x12 _x18 t _x9 _x13 _x19)
  exact c408 h h1 _x1 _x10 _x14 _x15 h0
theorem c8535 (_x30 : p true 1 4) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c8533 h t _x3 _x33 _x41 _x26 _x29)
  have h4 : ¬ p true 2 6 := fun t => c679 h _x26 h2 _x33 t _x41 h3
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h7 : ¬ p true 0 1 := fun t => c35 h _x26 t _x29 _x33 h6 h3
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c290 h _x6 h8 h1 _x17 t h5
  have h10 : ¬ p true 1 6 := fun t => c559 h _x26 h2 _x29 t _x41 h3
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p true 1 2 := fun t => c107 h _x26 h2 _x29 t h6 h3
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p true 5 6 := fun t => c673 h _x26 h2 _x33 h6 _x41 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p true 0 2 := fun t => c83 h _x26 t _x33 _x29 _x30 h3
  have h17 : ¬ p true 2 5 := fun t => c111 h _x26 h2 _x29 _x30 h6 t
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : ¬ p false 2 4 := fun t => c8477 h h15 _x30 h8 h17 h3 h5 h18 h10 t _x33 h1 _x26 _x29
  have h21 : ¬ p false 3 6 := fun t => c314 h _x6 h18 h13 h1 _x17 t
  have h22 : ¬ p false 1 3 := fun t => c280 h h18 h8 t _x17 h15 h5
  have h23 : ¬ p false 4 5 := fun t => c8527 h _x6 h19 h21 h5 h18 _x17 h11 t _x3 _x33 h1 _x41
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c8534 h t h23 h22 h21 h20 h19 h9 h5 h8 _x3 h1)
  have h25 : ¬ p false 0 4 := fun t => c8515 h h24 _x6 h5 t _x17 h2 h6 h1 _x41 _x26
  have h26 : ¬ p false 4 6 := fun t => c450 h _x6 h18 h19 h1 h24 t
  exact c1628 h _x3 h22 h9 h21 h25 h20 h23 h26
theorem c8536 (_x17 : p false 3 5) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c8533 h t _x3 _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 2 6 := fun t => c679 h _x26 h0 _x33 t _x41 h1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c559 h _x26 h0 _x29 t _x41 h1
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h7 : ¬ p true 1 2 := fun t => c107 h _x26 h0 _x29 t h6 h1
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c35 h _x26 t _x29 _x33 h6 h1
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c673 h _x26 h0 _x33 h6 _x41 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c290 h _x6 h10 h14 _x17 t h3
  have h16 : ¬ p true 1 4 := fun t => c8535 h t _x17 _x6 _x3 _x33 _x41 _x26 _x29
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c1400 h h9 h7 h16 h13 _x27 h2 t h11)
  have h19 : ¬ p false 0 4 := fun t => c8515 h h17 _x6 h3 t _x17 h0 h6 h14 _x41 _x26
  have h20 : ¬ p true 2 5 := fun t => c703 h _x26 h0 h18 _x41 h6 t
  have h21 : ¬ p true 0 2 := fun t => c631 h _x26 t _x33 h18 _x41 h1
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h24 : ¬ p false 3 6 := fun t => c304 h h23 h10 h5 t _x17 h22
  have h25 : ¬ p false 4 5 := fun t => c8527 h _x6 h22 h24 h3 h23 _x17 h5 t _x3 _x33 h14 _x41
  have h26 : ¬ p false 1 3 := fun t => c334 h _x6 h23 h22 _x17 t h5
  have h27 : ¬ p false 4 6 := fun t => c450 h _x6 h23 h22 h14 h17 t
  have h28 : ¬ p false 2 4 := fun t => c394 h _x6 h10 h17 t h22 h12
  exact c2158 h h26 h15 h28 h8 h27 h25 h14 _x3 h19 _x6 h23
theorem c8537 (_x18 : ¬ p false 3 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x17 : ¬ p false 3 5) (_x6 : p false 0 6) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c1618 h _x3 t _x17 _x18 _x4 _x13 _x19 _x20)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1623 h _x3 t _x17 _x18 _x4 _x13 _x19 _x20)
  exact c274 h _x6 _x1 h1 h0 _x14 _x21
theorem c8538 (_x30 : ¬ p true 1 4) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x11 : p false 1 6) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 2 6 := fun t => c679 h _x26 h0 _x33 t _x41 _x40
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p true 5 6 := fun t => c673 h _x26 h0 _x33 _x34 _x41 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c1400 h _x22 _x28 _x30 _x31 _x27 h1 t h5)
  have h10 : ¬ p true 2 5 := fun t => c703 h _x26 h0 h9 _x41 _x34 t
  have h11 : ¬ p true 0 2 := fun t => c631 h _x26 t _x33 h9 _x41 _x40
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h14 : ¬ p false 4 5 := fun t => c454 h _x6 h13 h12 t h8 _x11
  have h15 : ¬ p false 4 6 := fun t => c450 h _x6 h13 h12 h7 h8 t
  have h16 : ¬ p false 2 4 := fun t => c394 h _x6 h4 h8 t h12 h6
  have h17 : ¬ p false 0 4 := fun t => c470 h _x6 t h8 h7 h12 h2
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c8537 h t h17 h16 h15 h14 h12 _x17 _x6 h4 h6 _x3)
  have h19 : ¬ p false 2 3 := fun t => c296 h h13 h4 h7 h6 h18 t
  have h20 : ¬ p false 1 3 := fun t => c284 h h13 h4 t h18 h6 h12
  exact c2158 h h20 h19 h16 h3 h15 h14 h7 _x3 h17 _x6 h13
theorem c8539 (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c8533 h t _x3 _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 2 6 := fun t => c679 h _x26 h0 _x33 t _x41 h1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c559 h _x26 h0 _x29 t _x41 h1
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h7 : ¬ p true 1 2 := fun t => c107 h _x26 h0 _x29 t h6 h1
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c35 h _x26 t _x29 _x33 h6 h1
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c673 h _x26 h0 _x33 h6 _x41 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 3 5 := fun t => c8536 h t _x27 _x6 _x3 _x33 _x41 _x26 _x29
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c8538 h t h15 _x27 _x6 h5 h7 h9 h1 _x3 h6 _x33 h13 _x41 _x26)
  have h17 : ¬ p true 0 2 := fun t => c83 h _x26 t _x33 _x29 h16 h1
  have h18 : ¬ p true 2 5 := fun t => c111 h _x26 h0 _x29 h16 h6 t
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h21 : ¬ p false 2 4 := fun t => c8477 h h12 h16 h10 h18 h1 h3 h19 h4 t _x33 h14 _x26 _x29
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h21 _x29 t h15)
  have h23 : ¬ p false 4 5 := fun t => c400 h h19 h10 h22 t h12 h3
  have h24 : ¬ p false 4 6 := fun t => c404 h h19 h10 h22 t h12 h20
  have h25 : ¬ p false 0 4 := fun t => c464 h t h19 h3 h12 h14 h22
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c8537 h t h25 h21 h24 h23 h20 h15 _x6 h10 h12 _x3)
  have h27 : ¬ p false 2 3 := fun t => c296 h h19 h10 h14 h12 h26 t
  have h28 : ¬ p false 1 3 := fun t => c284 h h19 h10 t h26 h12 h20
  exact c2158 h h28 h27 h21 h8 h24 h23 h14 _x3 h25 _x6 h19
theorem c8540 (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c8533 h t _x3 _x33 _x41 _x26 _x29)
  have h3 : ¬ p true 1 2 := fun t => c107 h _x26 h0 _x29 t h1 h2
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c35 h _x26 t _x29 _x33 h1 h2
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c8539 h t _x6 _x3 _x33 _x41 _x26 _x29)
  have h8 : ¬ p true 3 6 := fun t => c739 h h7 _x26 h2 h1 _x33 t
  have h9 : ¬ p true 3 5 := fun t => c735 h h7 _x26 t _x33 h1 _x41
  have h10 : ¬ p true 2 5 := fun t => c675 h h7 h0 _x33 t h2 _x41
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  exact c266 h _x6 h6 h4 h13 h12 h11
theorem c8541 (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 5 6 := fun t => c673 h _x26 h3 _x33 h0 _x41 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c8533 h t _x3 _x33 _x41 _x26 _x29)
  have h7 : ¬ p true 0 1 := fun t => c35 h _x26 t _x29 _x33 h0 h6
  have h8 : ¬ p true 1 2 := fun t => c107 h _x26 h3 _x29 t h0 h6
  have h9 : ¬ p true 1 6 := fun t => c559 h _x26 h3 _x29 t _x41 h6
  have h10 : ¬ p true 2 6 := fun t => c679 h _x26 h3 _x33 t _x41 h6
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h15 : ¬ p false 0 6 := fun t => c8540 h t _x3 _x33 _x41 _x26 _x29
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h15 _x29)
  have h18 : ¬ p true 3 6 := fun t => c739 h h16 _x26 h6 h0 _x33 t
  have h19 : ¬ p true 2 5 := fun t => c675 h h16 h3 _x33 t h6 _x41
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h22 : ¬ p false 0 2 := fun t => c292 h t h11 h2 h17 h20 h14
  have h23 : ¬ p false 0 5 := fun t => c270 h t h11 h12 h14 h20 h17
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h25 : ¬ p true 1 4 := fun t => c83 h _x26 h24 _x33 _x29 t h6
  have h26 : ¬ p false 4 5 := fun t => c8523 h h16 h20 h14 h24 h17 t h3 h0 _x33 _x41 _x29
  have h27 : ¬ p false 2 4 := fun t => c8457 h h14 h21 h17 h11 h5 h24 h13 t _x33 _x41 _x26 _x29
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h25)
  have h29 : ¬ p false 3 4 := fun t => c786 h h28 h12 h14 h5 h17 t
  have h30 : ¬ p false 4 6 := fun t => c768 h h28 h12 h21 h17 h20 t
  exact c1012 h h22 _x3 h23 h15 h27 h29 h26 h30
theorem c8542 (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x24 : ¬ p true 0 3) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c791 h t _x29 _x33 _x34 _x40 _x42
  have h1 : ¬ p true 1 4 := fun t => c801 h t _x29 _x33 _x36 _x42 _x40
  exact c1243 h _x22 h1 _x31 h0 _x24 _x37 _x38 _x39
theorem c8543 (_x40 : p true 4 5) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h4 : ¬ p true 0 1 := fun t => c155 h _x27 t _x29 _x33 h3 _x41
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c288 h h0 h5 h2 _x14 t _x18
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c735 h _x27 _x26 t _x33 h3 _x41
  have h9 : ¬ p true 0 3 := fun t => c679 h _x26 t _x33 h7 _x41 _x40
  have h10 : ¬ p true 3 6 := fun t => c739 h _x27 _x26 _x40 h3 _x33 t
  have h11 : ¬ p true 3 4 := fun t => c741 h _x27 _x26 _x40 t _x33 h7
  have h12 : ¬ p true 5 6 := fun t => c8542 h t h11 h10 h9 _x40 h7 h4 h8 h3 _x33 h1 _x29
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 1 2 := fun t => c268 h h0 h5 t _x14 h13 _x18
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c501 h _x27 _x26 _x40 h3 h15 t
  have h17 : ¬ p true 1 4 := fun t => c499 h _x27 _x26 _x40 t h15 h7
  exact c1243 h h4 h17 h1 h16 h9 h11 h8 h10
theorem c8544 (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x3 : p false 0 3) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c1243 h _x22 _x30 _x31 _x32 _x24 t _x38 _x39)
  have h3 : ¬ p false 0 2 := fun t => c332 h _x3 t _x14 h0 h1 _x18
  have h4 : ¬ p true 0 2 := fun t => c625 h _x26 t _x33 h2 _x41 _x42
  exact c2 h h3 h4
theorem c8545 (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c257 h _x27 t _x34 _x33 _x29 _x32
  have h1 : ¬ p true 0 2 := fun t => c325 h _x26 t _x33 _x29 _x32 _x42
  exact c1111 h _x22 h1 _x24 h0 _x31 _x35 _x38 _x40
theorem c8546 (_x18 : p false 3 6) (_x35 : ¬ p true 2 5) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 0 1 := fun t => c155 h _x27 t _x29 _x33 h1 _x41
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 3 5 := fun t => c735 h _x27 _x26 t _x33 h1 _x41
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c288 h h5 h3 h7 h0 t _x18
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c8543 h t _x18 h0 _x27 _x33 _x41 _x26 _x29
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p true 1 4 := fun t => c4326 h h9 h6 _x33 t _x35 h10 _x29 h1 _x41 h4 _x27
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c520 h h5 h3 h13 h11 t _x18
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c673 h _x26 t _x33 h1 _x41 h15
  have h17 : ¬ p true 1 6 := fun t => c8545 h t h16 h15 h10 _x35 h2 h4 _x27 h1 _x33 h6 _x26 _x29
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c8544 h h17 t h16 h15 h12 _x18 h0 h2 h4 h5 _x33 h6 _x41 _x26)
  have h20 : ¬ p false 0 4 := fun t => c580 h t h5 _x18 h18 h7 h11
  have h21 : ¬ p true 0 4 := fun t => c709 h _x26 t h1 _x33 h19 h15
  exact c4 h h20 h21
theorem c8547 (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x35 : ¬ p true 2 5) (_x6 : ¬ p false 0 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p false 3 6 := fun t => c8546 h t _x35 h0 _x33 _x41 _x26 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c739 h h0 _x26 t h1 _x33 h3
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h6 : ¬ p true 0 1 := fun t => c155 h h0 t _x29 _x33 h1 _x41
  have h7 : ¬ p true 3 5 := fun t => c735 h h0 _x26 t _x33 h1 _x41
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : ¬ p true 0 4 := fun t => c709 h _x26 t h1 _x33 h3 _x42
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c1111 h h6 t _x24 h11 h10 _x35 h7 h4)
  have h14 : ¬ p true 1 4 := fun t => c3206 h h6 h11 _x24 h7 h10 t _x33 h4 _x41 _x35 _x29
  have h15 : ¬ p true 1 2 := fun t => c313 h _x26 h13 t _x29 h3 _x42
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  exact c128 h h12 h9 h8 h5 h17 h16
theorem c8548 (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c524 h _x3 _x1 _x9 t _x21 _x17
  have h1 : ¬ p false 2 4 := fun t => c48 h _x3 _x1 _x9 t _x14 _x17
  have h2 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h3 : ¬ p false 1 2 := fun t => c128 h _x4 _x3 _x17 _x14 t _x9
  have h4 : ¬ p false 1 6 := fun t => c576 h _x4 _x3 _x17 _x21 t _x9
  exact c1586 h h2 h3 _x12 h1 _x6 h4 _x18 h0
theorem c8549 (_x30 : ¬ p true 1 4) (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 2 3 := fun t => c54 h _x3 h4 h7 h1 h3 t
  have h9 : ¬ p false 0 4 := fun t => c8548 h t h8 h7 h0 _x18 h3 h4 h5 _x6 _x3
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c257 h h6 h10 _x34 _x33 _x29 t
  have h12 : ¬ p true 1 2 := fun t => c255 h h6 h10 _x34 t _x29 h2
  exact c1347 h _x22 h12 _x30 h11 _x35 _x38 _x40 _x42
theorem c8550 (_x42 : ¬ p true 5 6) (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 0 1 := fun t => c155 h h1 t _x29 _x33 _x34 _x41
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c8549 h t _x42 _x40 _x18 _x35 h2 _x38 _x6 _x3 _x34 _x33 _x29)
  have h6 : ¬ p true 0 2 := fun t => c203 h h1 t _x33 _x29 h5 _x41
  have h7 : ¬ p true 2 6 := fun t => c4326 h t _x31 _x33 h5 _x35 _x40 _x29 _x34 _x41 _x38 h1
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  exact c6736 h _x3 h4 _x34 h0 h9 h3 h8 _x6 _x29
theorem c8551 (_x35 : ¬ p true 2 5) (_x6 : ¬ p false 0 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 3 5 := fun t => c735 h h1 _x26 t _x33 h0 _x41
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : ¬ p false 3 6 := fun t => c8546 h t _x35 h1 _x33 _x41 _x26 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c739 h h1 _x26 t h0 _x33 h6
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c8550 h t h7 h5 _x35 h2 _x6 h3 h0 _x33 h4 _x41 _x29)
  have h9 : ¬ p true 0 3 := fun t => c673 h _x26 t _x33 h0 _x41 h8
  exact c8547 h h8 h9 _x35 _x6 _x33 _x41 _x26 _x29
theorem c8552 (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c8551 h t _x6 _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 3 4 := fun t => c731 h h0 _x26 h1 _x33 t _x41
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c377 h h0 _x26 h1 _x33 _x29 t
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h7 : ¬ p true 0 1 := fun t => c155 h h0 t _x29 _x33 h6 _x41
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p true 3 5 := fun t => c735 h h0 _x26 t _x33 h6 _x41
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h12 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p true 0 3 := fun t => c673 h _x26 t _x33 h6 _x41 _x42
  have h15 : ¬ p true 1 4 := fun t => c797 h t _x29 _x33 h1 _x42 _x41
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c1243 h h7 h15 h12 h4 h14 h2 h9 t)
  have h18 : ¬ p true 0 4 := fun t => c729 h _x26 t _x41 h17 _x33 h1
  have h19 : ¬ p true 4 5 := fun t => c739 h h0 _x26 t h6 _x33 h17
  have h20 : ¬ p true 1 2 := fun t => c375 h h0 _x26 h1 t _x29 h17
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h23 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h20)
  have h24 : ¬ p false 3 6 := fun t => c540 h h21 h8 h5 t h10 h22
  have h25 : ¬ p false 0 2 := fun t => c4881 h h21 h11 h8 t
  have h26 : ¬ p false 4 6 := fun t => c572 h h21 h11 h10 h13 h5 t
  have h27 : ¬ p false 5 6 := fun t => c576 h h21 h11 h10 t h5 h16
  have h28 : ¬ p false 2 4 := fun t => c126 h h21 h11 h10 h13 h23 t
  have h29 : ¬ p false 2 5 := fun t => c32 h h11 h8 h23 t h22 h3
  have h30 : ¬ p false 2 3 := fun t => c24 h h21 h8 h23 t h10 h22
  exact c1568 h h25 h30 h28 h29 _x6 h24 h26 h27
theorem c8553 (_x6 : ¬ p false 0 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t _x6 _x29)
  have h5 : ¬ p true 3 5 := fun t => c735 h h3 _x26 t _x33 h1 _x41
  have h6 : ¬ p true 0 1 := fun t => c155 h h3 t _x29 _x33 h1 _x41
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c8551 h t _x6 _x33 _x41 _x26 _x29)
  have h9 : ¬ p true 1 6 := fun t => c377 h h3 _x26 h8 _x33 _x29 t
  have h10 : ¬ p true 3 4 := fun t => c731 h h3 _x26 h8 _x33 t _x41
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : ¬ p true 5 6 := fun t => c8552 h t _x6 _x33 _x41 _x26 _x29
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c548 h h0 h7 h11 h14 t h12
  have h16 : ¬ p false 0 4 := fun t => c546 h t h7 h11 h14 h4 h12
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : ¬ p true 3 6 := fun t => c739 h h3 _x26 h17 h1 _x33 t
  have h20 : ¬ p true 0 3 := fun t => c675 h h3 t _x33 h8 h17 _x41
  have h21 : ¬ p true 1 4 := fun t => c133 h _x26 h18 t _x29 _x33 h8
  exact c1243 h h6 h21 h2 h9 h20 h10 h5 h19
theorem c8554 (_x27 : p true 0 6) (_x35 : p true 2 5) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 3 5 := fun t => c735 h _x27 _x26 t _x33 h1 _x41
  have h5 : ¬ p true 0 1 := fun t => c155 h _x27 t _x29 _x33 h1 _x41
  have h6 : ¬ p true 1 6 := fun t => c377 h _x27 _x26 _x35 _x33 _x29 t
  have h7 : ¬ p true 3 4 := fun t => c731 h _x27 _x26 _x35 _x33 t _x41
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h12 : ¬ p false 1 4 := fun t => c514 h h0 h9 t h11 h8 _x21
  have h13 : ¬ p false 0 4 := fun t => c598 h h0 t h11 h8 h3 h10
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  exact c133 h _x26 h15 h14 _x29 _x33 _x35
theorem c8555 (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 _x30 _x34 _x35
  have h2 : ¬ p true 0 4 := fun t => c133 h _x26 t _x30 _x29 _x33 _x35
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c1093 h _x22 h1 h2 _x27 _x31 _x38 t _x42)
  have h5 : ¬ p false 0 2 := fun t => c4881 h h3 _x3 h0 t
  have h6 : ¬ p true 0 2 := fun t => c83 h _x26 t _x33 _x29 _x30 h4
  exact c2 h h5 h6
theorem c8556 (_x25 : ¬ p true 0 4) (_x9 : p false 1 4) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 0 2 := fun t => c4881 h h8 h4 h0 t
  have h10 : ¬ p false 3 6 := fun t => c590 h h3 h8 _x9 h7 h1 t
  have h11 : ¬ p false 1 6 := fun t => c576 h h8 h4 h1 h2 t _x9
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : ¬ p true 4 5 := fun t => c631 h _x26 h12 _x33 h13 _x41 t
  exact c3110 h _x27 _x22 _x25 h14 _x42 _x38 h6 h5 h15 _x41 _x29
theorem c8557 (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 0 6 := fun t => c8554 h t _x35 h1 _x33 _x41 _x26 _x29
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h9 : ¬ p true 1 4 := fun t => c8555 h t _x22 _x38 h2 _x35 _x42 h4 h5 _x33 h6 _x26 _x29
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c514 h h3 h8 h10 t h0 h1
  have h12 : ¬ p false 4 6 := fun t => c570 h h3 h4 h0 h7 h10 t
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c8556 h t h10 _x22 _x38 h2 _x42 _x33 _x41 _x26 _x29)
  have h15 : ¬ p true 3 6 := fun t => c729 h _x26 h14 _x41 t _x33 _x35
  have h16 : ¬ p true 1 2 := fun t => c139 h _x26 h14 h13 _x29 t _x35
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c266 h h3 h8 h18 t h0 h17
  have h20 : ¬ p false 4 5 := fun t => c520 h h4 h8 h10 t h1 h17
  have h21 : ¬ p false 0 4 := fun t => c584 h t h4 h17 h1 h7 h10
  have h22 : ¬ p false 2 6 := fun t => c362 h h3 h4 h0 h7 h18 t
  have h23 : ¬ p false 0 2 := fun t => c314 h h3 t h18 h7 h0 h17
  have h24 : ¬ p false 2 3 := fun t => c354 h h3 h4 t h18 h7 h1
  exact c1468 h h23 h24 h19 h22 h21 h11 h20 h12
theorem c8558 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c35 h _x26 _x22 _x29 _x33 h2 t
  have h6 : ¬ p true 1 6 := fun t => c423 h _x26 _x22 t _x41 h2 _x35
  have h7 : ¬ p true 3 4 := fun t => c39 h _x26 _x22 _x29 t h2 _x35
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  exact c566 h h0 h1 h10 h8 h4 h9
theorem c8561 (_x4 : p false 0 4) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c4881 h _x4 _x3 _x1 t
  have h1 : ¬ p false 3 6 := fun t => c584 h _x4 _x3 t _x21 _x10 _x9
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c643 h _x26 h2 _x34 _x41 h3 _x38
theorem c8562 (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c8558 h t _x35 _x33 _x41 _x26 _x29
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c8557 h h0 t _x35 _x42 _x33 _x41 _x26 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p true 0 6 := fun t => c8554 h t _x35 h3 _x33 _x41 _x26 _x29
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p false 0 4 := fun t => c8561 h t h9 h1 h2 h3 h5 h6 h8 _x41 _x26
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c727 h _x26 h11 _x41 t _x33 h1
  have h13 : ¬ p true 1 2 := fun t => c135 h _x26 h11 h6 t _x29 h1
  have h14 : ¬ p true 3 6 := fun t => c729 h _x26 h11 _x41 t _x33 _x35
  exact c1400 h h0 h13 _x30 h7 h4 h12 h14 _x42
theorem c8563 (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 0 1 := fun t => c8558 h t _x35 _x33 _x41 _x26 _x29
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c8557 h h2 t _x35 _x42 _x33 _x41 _x26 _x29)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c8562 h t _x35 _x42 _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 0 2 := fun t => c91 h _x26 t h1 h5 _x29 h4
  have h7 : ¬ p true 0 4 := fun t => c133 h _x26 t h5 _x29 _x33 _x35
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  exact c4853 h h1 h9 h0 h8 h3
theorem c8564 (_x25 : ¬ p true 0 4) (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 0 2 := fun t => c4881 h h5 h2 h0 t
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c91 h _x26 h7 h3 _x30 _x29 t
  have h9 : ¬ p true 4 5 := fun t => c83 h _x26 h7 _x33 _x29 _x30 t
  have h10 : ¬ p true 0 6 := fun t => c203 h t h7 _x33 _x29 _x30 _x41
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c1095 h _x22 t _x25 h10 h4 h1 h8 _x42)
  have h12 : ¬ p true 1 6 := fun t => c3110 h h10 _x22 _x25 t _x42 h8 h4 h3 h9 _x41 _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c8517 h t h5 h7 h8 h12 h9 h11 _x33 _x41 _x26 _x29)
  exact c225 h h11 h7 h13 _x41 _x30 _x29
theorem c8565 (_x4 : p false 0 4) (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c8564 h t _x30 _x22 _x42 _x33 _x41 _x26 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c4881 h _x4 h4 h1 t
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c205 h h0 h9 _x33 _x29 t _x41
  have h11 : ¬ p true 3 5 := fun t => c91 h _x26 h9 h5 _x30 _x29 t
  have h12 : ¬ p true 4 5 := fun t => c83 h _x26 h9 _x33 _x29 _x30 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : ¬ p false 2 6 := fun t => c300 h h4 h1 h13 t h3 h14
  have h17 : ¬ p false 3 6 := fun t => c580 h _x4 h4 t h13 h7 h15
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  exact c8458 h h19 h11 h18 _x22 h0 _x42 h9 h10 _x33 _x41 _x26 _x29
theorem c8566 (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 1 6 := fun t => c205 h _x25 h7 _x33 _x29 t _x41
  have h9 : ¬ p true 4 5 := fun t => c83 h _x26 h7 _x33 _x29 _x30 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : ¬ p false 2 6 := fun t => c300 h h4 _x1 h10 t h1 _x17
  have h13 : ¬ p false 2 3 := fun t => c306 h h4 _x1 h10 h2 h1 t
  have h14 : ¬ p false 1 2 := fun t => c364 h h3 h4 _x17 h1 t h10
  have h15 : ¬ p false 3 4 := fun t => c566 h h3 h4 t h11 h6 h10
  have h16 : ¬ p false 4 6 := fun t => c544 h h4 _x1 h10 t h11 _x17
  have h17 : ¬ p false 1 4 := fun t => c574 h h3 h4 _x17 h11 t h10
  exact c1480 h _x2 h14 h13 h12 _x4 h17 h15 h16
theorem c8567 (_x23 : p true 0 2) (_x2 : p false 0 2) (_x38 : ¬ p true 3 5) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h5 : ¬ p true 1 6 := fun t => c205 h _x25 _x23 _x33 _x29 t _x41
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c300 h h4 h1 h6 t h3 h0
  have h8 : ¬ p false 3 6 := fun t => c304 h _x2 h1 h6 t h0 h3
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  exact c8458 h h10 _x38 h9 _x22 _x25 _x42 _x23 h5 _x33 _x41 _x26 _x29
theorem c8568 (_x11 : p false 1 6) (_x23 : ¬ p true 0 2) (_x38 : ¬ p true 3 5) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 2 6 := fun t => c300 h _x3 h1 _x11 t h2 h0
  have h4 : ¬ p false 1 2 := fun t => c364 h _x6 _x3 h0 h2 t _x11
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h7 : ¬ p true 0 6 := fun t => c253 h t _x25 _x30 _x29 _x33 h5
  have h8 : ¬ p true 0 3 := fun t => c229 h _x25 t _x29 h6 h5 _x41
  exact c1105 h _x22 _x23 h8 h7 _x31 _x35 _x38 _x42
theorem c8569 (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c8565 h t _x30 _x22 _x42 _x33 _x41 _x26 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c8564 h t _x30 _x22 _x42 _x33 _x41 _x26 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c8566 h t h9 h0 h1 _x30 h2 _x42 _x33 _x41 _x26 _x29)
  have h11 : ¬ p true 0 2 := fun t => c8567 h t h10 _x38 h1 _x22 _x42 _x33 _x41 _x26 _x29
  have h12 : ¬ p false 1 6 := fun t => c8568 h t h11 _x38 h1 _x30 _x22 h3 _x42 h4 h5 _x33 h7 _x41 _x29
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3178 h h11 _x22 t _x42 _x33 _x38 h13 h7 h6 h3 _x29)
  have h15 : ¬ p true 1 2 := fun t => c237 h h1 h14 _x33 t h13 _x41
  have h16 : ¬ p true 2 6 := fun t => c241 h h1 h14 _x33 t h13 _x30
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  exact c362 h h4 h5 h9 h8 h17 h18
theorem c8570 (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x35 : ¬ p true 2 5) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 4 6 := fun t => c412 h _x2 _x1 _x10 h1 t h0
  have h3 : ¬ p false 1 4 := fun t => c430 h _x6 _x2 _x7 t h1 _x21
  have h4 : ¬ p false 2 4 := fun t => c446 h _x6 _x2 t h1 _x10 _x11
  exact c7408 h h2 _x4 _x10 _x36 _x35 _x40 _x21 h4 _x29 h3 _x17
theorem c8571 (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c8564 h t _x30 _x22 _x42 _x33 _x41 _x26 _x29)
  have h10 : ¬ p false 0 4 := fun t => c8565 h t _x30 _x22 _x42 _x33 _x41 _x26 _x29
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c8569 h t _x30 _x22 _x42 _x33 _x41 _x26 _x29)
  have h12 : ¬ p true 0 2 := fun t => c91 h _x26 t h6 _x30 _x29 h11
  have h13 : ¬ p true 1 6 := fun t => c607 h _x26 h9 _x41 t _x29 h11
  have h14 : ¬ p true 2 6 := fun t => c727 h _x26 h9 _x41 t _x33 h11
  have h15 : ¬ p true 1 2 := fun t => c135 h _x26 h9 h6 t _x29 h11
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h20 : ¬ p false 2 3 := fun t => c306 h h5 h0 h17 h3 h2 t
  have h21 : ¬ p false 3 6 := fun t => c332 h h5 h16 h2 h8 h17 t
  have h22 : ¬ p false 1 3 := fun t => c336 h h5 h16 h2 h3 h17 t
  have h23 : ¬ p false 3 5 := fun t => c340 h h5 h16 h18 h17 h8 t
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c8570 h t h23 h19 h17 h16 h14 h10 h0 h1 h3 h4 h8 _x29)
  have h25 : ¬ p false 2 4 := fun t => c8477 h h3 _x30 h0 h1 h24 h18 h16 h13 t _x33 h8 _x26 _x29
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h25 _x29 t h23)
  have h27 : ¬ p false 4 5 := fun t => c430 h h4 h16 h19 h26 t h3
  have h28 : ¬ p false 4 6 := fun t => c404 h h16 h0 h26 t h3 h2
  exact c1613 h h22 h20 h23 h21 h10 h25 h27 h28
theorem c8572 (_x38 : p true 3 5) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p true 1 4 := fun t => c8571 h t _x22 _x42 _x33 _x41 _x26 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c394 h h1 h0 h6 t h3 h4
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p true 0 6 := fun t => c735 h t _x26 _x38 _x33 h9 _x41
  have h13 : ¬ p false 0 4 := fun t => c8561 h t h6 _x38 h0 h4 h8 h9 h11 _x41 _x26
  have h14 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 _x38
  have h15 : ¬ p true 2 6 := fun t => c727 h _x26 _x25 _x41 t _x33 _x38
  have h16 : ¬ p true 1 2 := fun t => c135 h _x26 _x25 h9 t _x29 _x38
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c1400 h _x22 h16 h5 h10 h12 h15 t _x42)
  have h20 : ¬ p false 2 3 := fun t => c306 h h8 h0 h17 h4 h3 t
  have h21 : ¬ p false 1 3 := fun t => c350 h h1 h8 t h11 h3 h18
  have h22 : ¬ p false 3 5 := fun t => c300 h h8 h0 h17 h18 h3 t
  have h23 : ¬ p false 3 6 := fun t => c288 h h8 h0 h11 h3 h18 t
  have h24 : ¬ p false 4 5 := fun t => c398 h h1 h0 h6 t h3 h18
  have h25 : ¬ p true 0 2 := fun t => c643 h _x26 t h9 _x41 h19 _x38
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c1613 h h21 h20 h22 h23 h13 h7 h24 t)
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h25)
  exact c404 h h27 h0 h6 h26 h4 h3
theorem c8573 (_x11 : p false 1 6) (_x23 : ¬ p true 0 2) (_x38 : ¬ p true 3 5) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x22 : ¬ p true 0 1) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : ¬ p false 2 6 := fun t => c300 h _x3 h1 _x11 t h2 h0
  have h4 : ¬ p false 1 2 := fun t => c364 h _x6 _x3 h0 h2 t _x11
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h7 : ¬ p true 0 3 := fun t => c229 h _x25 t _x29 h6 h5 _x41
  have h8 : ¬ p true 0 6 := fun t => c259 h t _x25 _x37 _x29 h6 h5
  exact c1105 h _x22 _x23 h7 h8 _x31 _x35 _x38 _x42
theorem c8574 (_x2 : p false 0 2) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c8572 h t _x25 _x22 _x42 _x33 _x41 _x26 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 1 4 := fun t => c8571 h t _x22 _x42 _x33 _x41 _x26 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c562 h h2 h1 t h7 h4 h5
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h12 : ¬ p true 0 2 := fun t => c8567 h t _x2 h0 _x25 _x22 _x42 _x33 _x41 _x26 _x29
  have h13 : ¬ p false 1 6 := fun t => c8573 h t h12 h0 _x25 h9 _x22 h10 _x42 h2 h1 h3 _x41 _x29
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 0 6 := fun t => c257 h t _x25 h11 _x33 _x29 h14
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3178 h h12 _x22 t _x42 _x33 h0 h14 h3 h11 h10 _x29)
  have h17 : ¬ p true 1 2 := fun t => c237 h _x25 h16 _x33 t h14 _x41
  have h18 : ¬ p true 4 5 := fun t => c559 h _x26 h16 _x29 h14 _x41 t
  have h19 : ¬ p true 2 6 := fun t => c233 h _x25 h16 _x29 h14 t h11
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c1400 h _x22 h17 h6 h3 h15 h19 t _x42)
  exact c7096 h h10 h3 h0 h20 _x2 h7 _x41 h18 h2 h1
theorem c8575 (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p true 1 4 := fun t => c8571 h t _x22 _x42 _x33 _x41 _x26 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c562 h h1 h0 t h6 h3 h4
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h9 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p true 3 5 := fun t => c8572 h t _x25 _x22 _x42 _x33 _x41 _x26 _x29
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 4 6 := fun t => c570 h h1 h0 h12 h3 h6 t
  have h14 : ¬ p false 0 2 := fun t => c8574 h t _x25 _x22 _x42 _x33 _x41 _x26 _x29
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c205 h _x25 h15 _x33 _x29 t _x41
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c306 h h0 h8 h17 h4 h10 t
  have h19 : ¬ p false 0 4 := fun t => c576 h t h0 h12 h4 h17 h6
  have h20 : ¬ p false 2 6 := fun t => c300 h h0 h8 h17 t h10 h12
  have h21 : ¬ p false 1 2 := fun t => c364 h h1 h0 h12 h10 t h17
  have h22 : ¬ p false 4 5 := fun t => c574 h h1 h0 h12 t h6 h17
  exact c1478 h h14 h21 h18 h20 h19 h7 h22 h13
theorem c8576 (_x22 : ¬ p true 0 1) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h9 : ¬ p true 1 4 := fun t => c8571 h t _x22 _x42 _x33 _x41 _x26 _x29
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c562 h h3 h4 t h10 h7 h2
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c8575 h t _x22 _x42 _x33 _x41 _x26 _x29
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c4881 h h14 h4 h8 t
  have h16 : ¬ p true 3 5 := fun t => c8561 h h14 h10 t h8 h2 h4 h5 h7 _x41 _x26
  have h17 : ¬ p false 1 2 := fun t => c466 h h3 h14 h10 t h1 h2
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c8556 h h13 h10 _x22 h16 t _x42 _x33 _x41 _x26 _x29)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h h17 t)
  exact c191 h h19 h18 h20 _x29 h12 _x41
theorem c8577 (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p true 3 6 := fun t => c165 h h0 _x22 _x29 t _x41 _x34
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 1 4 := fun t => c584 h _x4 _x3 h2 _x21 _x10 t
  have h4 : ¬ p false 2 4 := fun t => c710 h _x6 _x4 t _x14 _x17 h2
  have h5 : ¬ p false 1 3 := fun t => c602 h _x6 _x4 _x19 _x10 t h2
  have h6 : ¬ p false 1 6 := fun t => c580 h _x4 _x3 h2 t _x10 _x19
  have h7 : ¬ p false 2 6 := fun t => c700 h _x4 _x3 h2 t _x14 _x19
  have h8 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 _x19 _x14 t h2
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1180 h t h5 h3 h6 _x2 h8 h4 h7)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h11 : ¬ p false 3 4 := fun t => c534 h _x4 h9 _x10 _x21 h2 t
  have h12 : ¬ p true 3 4 := fun t => c189 h h0 _x22 h10 _x41 t _x33
  exact c16 h h11 h12
theorem c8578 (_x23 : p true 0 2) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c165 h _x23 _x22 _x29 t _x41 _x34
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c650 h _x6 _x2 _x14 _x19 t h1
  have h3 : ¬ p false 2 6 := fun t => c660 h _x4 _x2 t h1 _x17 _x19
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  exact c161 h _x23 _x22 _x29 h4 _x41 h5
theorem c8579 (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x42 : ¬ p true 5 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 0 6 := fun t => c155 h t _x22 _x29 _x33 _x34 _x41
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c8577 h t h5 h0 h1 _x22 h3 h4 _x6 _x3 _x34 _x33 _x10 _x41 _x29)
  have h7 : ¬ p true 0 2 := fun t => c8578 h t h6 h5 h0 h1 _x22 h3 _x6 _x34 _x41 _x29
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c1087 h h7 t _x25 h2 _x35 _x38 _x40 _x42)
  have h9 : ¬ p true 1 6 := fun t => c187 h h8 _x22 t _x41 _x34 _x33
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c598 h _x6 h0 t h5 _x10 h10
  have h12 : ¬ p false 1 2 := fun t => c364 h _x6 _x3 h5 h3 t h10
  have h13 : ¬ p false 2 6 := fun t => c340 h _x3 h6 t h10 _x10 h5
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h12 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  exact c153 h h8 _x22 h15 h16 _x41 h14
theorem c8580 (_x25 : ¬ p true 0 4) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c8576 h t _x42 _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 4 5 := fun t => c35 h _x26 h1 _x29 _x33 h0 t
  have h3 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c8579 h t _x25 h2 h1 h3 _x42 h6 h7 h0 _x33 h9 _x41 _x29)
  have h12 : ¬ p true 1 4 := fun t => c47 h _x26 h1 t h0 _x33 h11
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c562 h h6 h7 t h13 h9 h5
  have h15 : ¬ p false 1 2 := fun t => c466 h h6 h10 h13 t h4 h5
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  exact c27 h _x26 h1 h17 h0 h16 h11
theorem c8581 (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c8576 h t _x42 _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 4 5 := fun t => c35 h _x26 h5 _x29 _x33 h4 t
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c8580 h t _x42 _x33 _x41 _x26 _x29)
  have h9 : ¬ p true 2 6 := fun t => c157 h h8 h5 _x29 _x33 t _x41
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c686 h h1 h0 t h7 h3 h10
  have h12 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c350 h h1 h0 t h13 h3 h10
  have h15 : ¬ p true 1 6 := fun t => c607 h _x26 h8 _x41 t _x29 _x38
  have h16 : ¬ p true 1 2 := fun t => c135 h _x26 h8 h4 t _x29 _x38
  have h17 : ¬ p true 1 4 := fun t => c47 h _x26 h5 t h4 _x33 _x38
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : ¬ p false 2 3 := fun t => c358 h h1 h0 t h3 h13 h18
  have h22 : ¬ p false 3 5 := fun t => c574 h h1 h0 t h7 h20 h18
  have h23 : ¬ p false 0 2 := fun t => c454 h h1 t h3 h7 h20 h18
  have h24 : ¬ p false 0 4 := fun t => c484 h h1 t h7 h3 h19 h18
  have h25 : ¬ p false 0 1 := fun t => c398 h h1 t h20 h7 h3 h10
  have h26 : ¬ p false 0 5 := fun t => c498 h h1 t h7 h20 h19 h10
  exact c986 h h25 h23 h24 h26 h14 h21 h11 h22
theorem c8582 (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 2 5 := fun t => c8563 h t _x42 _x33 _x41 _x26 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c8576 h t _x42 _x33 _x41 _x26 _x29)
  have h9 : ¬ p true 0 6 := fun t => c155 h t h8 _x29 _x33 h2 _x41
  have h10 : ¬ p true 4 5 := fun t => c35 h _x26 h8 _x29 _x33 h2 t
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c8580 h t _x42 _x33 _x41 _x26 _x29)
  have h13 : ¬ p true 2 6 := fun t => c157 h h12 h8 _x29 _x33 t _x41
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c350 h h0 h1 t h4 h7 h14
  have h16 : ¬ p false 3 4 := fun t => c686 h h0 h1 t h11 h7 h14
  have h17 : ¬ p true 3 5 := fun t => c8581 h t _x42 _x33 _x41 _x26 _x29
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 1 2 := fun t => c362 h h0 h1 h18 h4 t h14
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h h19 t)
  have h21 : ¬ p true 3 6 := fun t => c145 h h12 h8 h20 _x33 t _x41
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c1891 h h3 h6 h17 h10 h9 t h13 h21)
  have h24 : ¬ p false 0 4 := fun t => c700 h t h1 h22 h14 h7 h11
  have h25 : ¬ p false 0 1 := fun t => c288 h h1 t h4 h7 h14 h22
  have h26 : ¬ p true 0 2 := fun t => c205 h h12 t _x33 _x29 h23 _x41
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h26)
  have h28 : ¬ p false 1 6 := fun t => c340 h h1 h27 h14 t h4 h18
  have h29 : ¬ p false 4 6 := fun t => c664 h h1 h27 h14 t h11 h18
  exact c6777 h h22 h25 h15 h29 h28 h1 h5 h24 h27 h4 h11 h16
theorem c8583 (_x22 : p true 0 1) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c8582 h t _x33 _x41 _x26 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h4 : ¬ p true 3 4 := fun t => c505 h _x26 _x22 _x29 t _x41 h0
  have h5 : ¬ p true 2 6 := fun t => c277 h _x26 _x22 _x29 _x33 t h0
  have h6 : ¬ p true 4 5 := fun t => c35 h _x26 _x22 _x29 _x33 h3 t
  have h7 : ¬ p true 2 5 := fun t => c8558 h _x22 t _x33 _x41 _x26 _x29
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  exact c686 h h1 h2 h8 h10 h11 h9
theorem c8584 (_x15 : p false 2 6) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x42 : p true 5 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c686 h _x6 _x3 _x16 t _x14 _x15
  have h1 : ¬ p false 3 6 := fun t => c288 h _x3 _x1 _x10 _x14 _x15 t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h4 : ¬ p true 0 4 := fun t => c709 h _x26 t _x34 _x33 h3 _x42
  have h5 : ¬ p true 0 2 := fun t => c631 h _x26 t _x33 h3 _x41 h2
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  exact c4822 h h0 h6 _x3 h7 _x1
theorem c8585 (_x40 : p true 4 5) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c8582 h t _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 0 1 := fun t => c8583 h t _x33 _x41 _x26 _x29
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c8584 h t _x16 _x14 h7 h5 h4 h3 h2 _x33 h1 _x41 _x26
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c60 h h3 h7 h1 _x14 t _x16
  have h11 : ¬ p true 0 3 := fun t => c673 h _x26 t _x33 h2 _x41 h5
  have h12 : ¬ p true 1 6 := fun t => c791 h t _x29 _x33 h2 _x40 h5
  have h13 : ¬ p true 1 4 := fun t => c801 h t _x29 _x33 h9 h5 _x40
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : ¬ p false 5 6 := fun t => c562 h h4 h3 _x16 h15 h1 t
  have h17 : ¬ p false 0 2 := fun t => c100 h h3 t _x14 h1 h15 _x16
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c625 h _x26 h18 _x33 t _x41 h5
  have h20 : ¬ p true 3 6 := fun t => c631 h _x26 h18 _x33 t _x41 _x40
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c8542 h h5 h19 h20 h11 _x40 h9 h6 t h2 _x33 h0 _x29)
  have h22 : ¬ p true 0 4 := fun t => c629 h t h18 _x33 h21 h5 _x41
  have h23 : ¬ p false 0 4 := fun t => c6996 h h8 h10 h17 _x40 h14 h9 h16 h1 _x16 _x26 h15 _x41 t h18 h21 _x33 h4
  exact c4 h h23 h22
theorem c8586 (_x16 : p false 3 4) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c8583 h t _x33 _x41 _x26 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c8582 h t _x33 _x41 _x26 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c8585 h t _x16 _x14 _x33 _x41 _x26 _x29
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c566 h h3 h4 _x16 h9 h7 t
  have h11 : ¬ p false 1 2 := fun t => c32 h h4 h1 t _x14 h9 _x16
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h14 : ¬ p true 0 4 := fun t => c477 h _x26 t h5 h13 h12 h2
  have h15 : ¬ p true 0 2 := fun t => c325 h _x26 t _x33 _x29 h12 h2
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  exact c4881 h h16 h4 h1 h17
theorem c8587 (_x14 : p false 2 5) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c8583 h t _x33 _x41 _x26 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c8582 h t _x33 _x41 _x26 _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c8586 h t _x14 _x33 _x41 _x26 _x29
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c625 h _x26 t _x33 h8 _x41 h2
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c4853 h h4 t h3 h10 h1
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c709 h _x26 h12 h4 _x33 t h2
  have h14 : ¬ p true 2 6 := fun t => c717 h _x26 h12 h8 _x33 t h2
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  exact c288 h h3 h1 h6 _x14 h16 h15
theorem c8588 (_x16 : ¬ p false 3 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c8582 h t _x33 _x41 _x26 _x29)
  have h1 : ¬ p false 2 5 := fun t => c8587 h t _x33 _x41 _x26 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : ¬ p true 1 4 := fun t => c797 h t _x29 _x33 h2 h0 _x41
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c8583 h t _x33 _x41 _x26 _x29
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h8 : ¬ p true 0 3 := fun t => c673 h _x26 t _x33 h7 _x41 h0
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h11 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h14 : ¬ p true 0 2 := fun t => c625 h _x26 t _x33 h13 _x41 h0
  have h15 : ¬ p true 1 6 := fun t => c803 h t _x29 h13 h7 h2 h0
  have h16 : ¬ p true 1 2 := fun t => c777 h _x29 t h2 h0 _x41 h13
  have h17 : ¬ p true 0 6 := fun t => c731 h t _x26 h2 _x33 h13 _x41
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c903 h h14 h8 t h17 h16 h3 h11 h15)
  have h22 : ¬ p true 3 6 := fun t => c3026 h h14 h17 h3 h16 h15 h11 h8 h0 h7 t _x33
  have h23 : ¬ p false 0 4 := fun t => c4853 h h7 t h10 h18 h6
  have h24 : ¬ p false 2 4 := fun t => c8482 h h21 h4 h0 h2 h18 h19 t _x33 _x41 _x26
  have h25 : ¬ p true 2 6 := fun t => c717 h _x26 h21 h13 _x33 t h0
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h25)
  have h28 : ¬ p false 0 5 := fun t => c368 h t h10 h26 h27 h20 h12
  have h29 : ¬ p false 4 6 := fun t => c196 h h10 h18 h20 h4 t h26
  have h30 : ¬ p false 3 5 := fun t => c314 h h9 h18 h20 h12 t h26
  have h31 : ¬ p false 5 6 := fun t => c316 h h10 h18 h20 h12 t h26
  exact c1768 h h23 h24 _x16 h29 h28 h1 h30 h31
theorem c8589 (_x36 : p true 2 6) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h1 : ¬ p true 0 1 := fun t => c8583 h t _x33 _x41 _x26 _x29
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c8588 h t _x33 _x41 _x26 _x29)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c8582 h t _x33 _x41 _x26 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h8 : ¬ p true 3 6 := fun t => c709 h _x26 _x25 h7 _x33 t h6
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c530 h h0 h2 h4 t h5 h9
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c673 h _x26 t _x33 h7 _x41 h6
  have h13 : ¬ p true 3 4 := fun t => c717 h _x26 _x25 t _x33 _x36 h6
  have h14 : ¬ p true 3 5 := fun t => c727 h _x26 _x25 _x41 _x36 _x33 t
  exact c8542 h h6 h13 h8 h12 h11 _x36 h1 h14 h7 _x33 h3 _x29
theorem c8590 (_x25 : p true 0 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c8588 h t _x33 _x41 _x26 _x29)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c8582 h t _x33 _x41 _x26 _x29)
  have h2 : ¬ p false 2 5 := fun t => c8587 h t _x33 _x41 _x26 _x29
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c797 h t _x29 _x33 h3 h1 _x41
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c8583 h t _x33 _x41 _x26 _x29
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h9 : ¬ p true 0 3 := fun t => c673 h _x26 t _x33 h8 _x41 h1
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h12 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p true 3 6 := fun t => c709 h _x26 _x25 h8 _x33 t h1
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c530 h h10 h7 h13 t h0 h15
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c8589 h t _x25 _x33 _x41 _x26 _x29
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : ¬ p false 1 2 := fun t => c242 h h10 h11 h0 h5 t h19
  have h21 : ¬ p false 0 2 := fun t => c172 h t h7 h5 h0 h15 h19
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c7 h h20 t)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h24 : ¬ p true 3 5 := fun t => c73 h _x25 h23 h22 _x29 t h17
  exact c7038 h h5 h14 h23 h15 h8 h22 h9 _x33 h13 h0 _x41 h7 h24 h10
theorem c8591 (_x33 : p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c8506 h t _x33 _x41 _x26 _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c8541 h t _x33 _x41 _x26 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c8553 h t _x33 _x41 _x26 _x29)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c8582 h t _x33 _x41 _x26 _x29)
  have h6 : ¬ p true 0 1 := fun t => c8583 h t _x33 _x41 _x26 _x29
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c8587 h t _x33 _x41 _x26 _x29
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c797 h t _x29 _x33 h9 h5 _x41
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c8588 h t _x33 _x41 _x26 _x29)
  have h13 : ¬ p false 5 6 := fun t => c562 h h4 h3 h12 h11 h1 t
  have h14 : ¬ p true 0 4 := fun t => c8590 h t _x33 _x41 _x26 _x29
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c4880 h h8 h15 h3 t h7
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c325 h _x26 h17 _x33 _x29 t h5
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 4 5 := fun t => c566 h h4 h3 h12 t h1 h19
  have h21 : ¬ p false 3 5 := fun t => c598 h h4 h15 h12 t h1 h19
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c17 h h21 t)
  have h24 : ¬ p true 3 6 := fun t => c631 h _x26 h17 _x33 t _x41 h22
  have h25 : ¬ p true 1 2 := fun t => c765 h _x29 t h2 _x41 h5 h23
  have h26 : ¬ p false 2 3 := fun t => c5792 h t _x29 h23 h17
  have h27 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h24)
  have h28 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h25)
  have h29 : ¬ p false 0 5 := fun t => c612 h h4 t h1 h11 h12 h27
  have h30 : ¬ p false 2 4 := fun t => c246 h h15 h3 h27 h19 h28 t
  have h31 : ¬ p false 2 6 := fun t => c242 h h4 h3 h12 h11 h28 t
  exact c1518 h h16 h26 h30 h31 h29 h21 h20 h13
theorem c8592 (_x38 : p true 3 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x36 : p true 2 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c817 h t _x29 _x38 _x42 _x36 _x34
  have h1 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 _x38 t
  have h2 : ¬ p true 1 6 := fun t => c815 h t _x29 _x38 _x40 _x34 _x36
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  exact c208 h _x4 h4 _x12 _x18 h5 h3
theorem c8593 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c88 h _x4 _x2 h2 _x17 h4 t
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h6 _x41 _x42
  have h8 : ¬ p true 0 1 := fun t => c397 h _x26 t h6 _x34 h0 _x42
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  exact c4875 h _x15 _x4 h9 _x2 h10
theorem c8594 (_x30 : p true 1 4) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : ¬ p true 1 2 := fun t => c433 h _x26 _x23 t _x30 _x41 _x42
  have h3 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 _x30 _x41 _x42
  have h4 : ¬ p true 0 1 := fun t => c397 h _x26 t _x30 _x34 _x36 _x42
  have h5 : ¬ p true 1 6 := fun t => c459 h _x26 _x23 _x36 t _x30 _x40
  exact c1249 h h4 h2 h1 h5 h3 h0 _x38 _x39
theorem c8595 (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1259 h _x22 t _x30 _x31 _x24 _x33 _x38 _x39)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1244 h _x22 _x30 _x31 t _x24 _x33 _x38 _x39)
  exact c501 h _x27 _x26 _x40 _x34 h0 h1
theorem c8596 (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c8594 h t _x23 _x38 _x40 _x39 _x36 _x34 _x42 _x41 _x26 _x29
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c8595 h t _x22 _x27 h0 _x38 _x40 _x39 _x34 h1 h2 _x26)
  have h4 : ¬ p true 1 2 := fun t => c227 h _x27 h3 _x29 t _x34 _x41
  have h5 : ¬ p true 3 4 := fun t => c669 h h3 _x23 _x36 _x42 _x40 t
  exact c1257 h _x22 h4 h0 h2 h1 h5 _x38 _x39
theorem c8597 (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c8592 h t _x40 h0 h1 _x4 _x34 _x42 h3 _x29
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c8593 h t h7 _x15 _x4 _x34 _x42 _x41 _x26 _x29
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c8594 h t h9 h6 _x40 _x39 h1 _x34 _x42 _x41 _x26 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c590 h t _x4 h11 h5 h7 h0
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c8596 h t h13 h9 h6 _x40 _x39 h1 _x34 _x42 _x41 _x26 _x29)
  have h15 : ¬ p true 1 2 := fun t => c385 h _x26 h14 t _x34 _x41 _x42
  have h16 : ¬ p true 3 4 := fun t => c505 h _x26 h14 _x29 t _x41 _x42
  have h17 : ¬ p true 1 6 := fun t => c419 h _x26 h14 t h1 _x34 _x40
  exact c1237 h h15 h10 h4 h17 h2 h16 h6 _x39
theorem c8598 (_x22 : p true 0 1) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x19 : p false 4 5) (_x39 : ¬ p true 3 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 1 2 := fun t => c385 h _x26 _x22 t _x34 _x41 _x42
  have h5 : ¬ p true 3 4 := fun t => c505 h _x26 _x22 _x29 t _x41 _x42
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c1237 h h4 _x30 h2 t h0 h5 _x38 _x39)
  have h8 : ¬ p false 0 3 := fun t => c116 h _x4 t h1 h6 h3 _x19
  have h9 : ¬ p true 0 3 := fun t => c217 h t _x23 _x34 _x41 h7 _x29
  exact c3 h h8 h9
theorem c8599 (_x30 : ¬ p true 1 4) (_x2 : ¬ p false 0 2) (_x38 : ¬ p true 3 5) (_x19 : p false 4 5) (_x39 : ¬ p true 3 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 0 6 := fun t => c590 h t _x4 h7 h6 h1 h2
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c8598 h t _x30 h0 _x38 _x19 _x39 _x4 _x34 _x42 _x41 _x26 _x29
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c62 h _x4 h11 h6 h1 h4 t
  have h13 : ¬ p false 4 6 := fun t => c528 h _x4 h11 h6 h1 h2 t
  have h14 : ¬ p false 1 6 := fun t => c540 h _x4 h11 t h2 h1 _x19
  have h15 : ¬ p false 1 2 := fun t => c24 h _x4 h11 t h4 h1 _x19
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 3 4 := fun t => c215 h h9 h0 _x34 t _x29 h16
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c58 h _x4 h11 h6 t h4 h18
  have h20 : ¬ p false 5 6 := fun t => c534 h _x4 h11 h6 t h2 h18
  exact c1574 h _x2 h15 h12 h19 h8 h14 h13 h20
theorem c8600 (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c8597 h t _x39 _x15 _x4 _x34 _x42 _x41 _x26 _x29
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : ¬ p false 0 2 := fun t => c8593 h t h5 _x15 _x4 _x34 _x42 _x41 _x26 _x29
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c8599 h t h6 _x38 h1 _x39 _x4 _x34 _x42 _x41 _x26 _x29)
  have h9 : ¬ p true 1 2 := fun t => c433 h _x26 h7 t h8 _x41 _x42
  have h10 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h8 _x41 _x42
  have h11 : ¬ p true 0 1 := fun t => c397 h _x26 t h8 _x34 h2 _x42
  have h12 : ¬ p true 1 6 := fun t => c445 h _x26 h7 _x34 h8 t _x42
  exact c1249 h h11 h9 h4 h12 h10 h3 _x38 _x39
theorem c8601 (_x39 : ¬ p true 3 6) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c8600 h t _x39 _x15 _x4 _x34 _x42 _x41 _x26 _x29)
  have h7 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 h6
  have h8 : ¬ p true 1 4 := fun t => c817 h t _x29 h6 _x42 h0 _x34
  have h9 : ¬ p true 0 2 := fun t => c5792 h h2 _x29 h6 t
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h13 : ¬ p false 0 6 := fun t => c250 h t _x4 h11 h10 h2 h5
  have h14 : ¬ p false 3 5 := fun t => c88 h _x4 h12 h2 t h4 h11
  exact c6727 h h14 h13 _x29
theorem c8602 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c703 h _x26 _x24 _x39 _x41 _x34 t
  have h1 : ¬ p true 4 5 := fun t => c699 h _x26 _x24 _x39 _x36 _x34 t
  have h2 : ¬ p true 3 4 := fun t => c685 h _x26 _x24 t _x34 _x36 _x42
  exact c1511 h _x23 _x28 _x33 h0 _x25 _x30 h2 h1
theorem c8603 (_x38 : p true 3 5) (_x15 : ¬ p false 2 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c8601 h t _x15 h0 _x34 _x42 _x41 _x26 _x29)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 _x38
  have h8 : ¬ p true 1 4 := fun t => c817 h t _x29 _x38 _x42 h2 _x34
  have h9 : ¬ p true 0 2 := fun t => c643 h _x26 t _x34 _x41 h1 _x38
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h12 : ¬ p true 0 3 := fun t => c8602 h t h9 h8 h7 h1 h2 _x25 _x34 _x42 h3 _x41 _x26
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c4875 h _x15 h0 h13 h11 t
  have h15 : ¬ p false 2 5 := fun t => c120 h h0 h13 h4 t h6 h10
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  exact c283 h _x26 h16 _x29 h1 h2 h17
theorem c8604 (_x15 : ¬ p false 2 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c8601 h t _x15 h0 _x34 _x42 _x41 _x26 _x29)
  have h7 : ¬ p true 3 5 := fun t => c8603 h t _x15 _x25 _x34 _x42 _x41 _x26 _x29
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c8593 h t h8 _x15 h0 _x34 _x42 _x41 _x26 _x29
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c637 h _x26 h10 _x34 t h6 _x42
  have h12 : ¬ p true 0 1 := fun t => c165 h h10 t _x29 h6 _x41 _x34
  have h13 : ¬ p true 1 2 := fun t => c313 h _x26 h10 t _x29 h6 _x42
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h17 : ¬ p false 2 5 := fun t => c58 h h0 h15 h4 t h2 h14
  have h18 : ¬ p false 4 5 := fun t => c8196 h h2 t h15 h10 h6 h16 h0 _x29
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h21 : ¬ p true 1 4 := fun t => c821 h t _x29 h6 h5 h19 h20
  have h22 : ¬ p true 0 3 := fun t => c703 h _x26 t h6 _x41 _x34 h19
  exact c1261 h h12 h13 h21 h3 h22 h1 h11 h7
theorem c8605 (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x38 : ¬ p true 3 5) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 0 2 := fun t => c88 h _x4 t h3 h4 h1 h5
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c637 h _x26 h7 _x34 t _x39 _x42
  have h9 : ¬ p true 0 1 := fun t => c165 h h7 t _x29 _x39 _x41 _x34
  have h10 : ¬ p true 1 2 := fun t => c313 h _x26 h7 t _x29 _x39 _x42
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c1261 h h9 h10 _x30 h0 t h2 h8 _x38)
  have h14 : ¬ p false 2 5 := fun t => c58 h _x4 h12 h1 t h3 h11
  have h15 : ¬ p true 2 5 := fun t => c703 h _x26 h13 _x39 _x41 _x34 t
  exact c14 h h14 h15
theorem c8606 (_x28 : ¬ p true 1 2) (_x19 : ¬ p false 4 5) (_x39 : ¬ p true 3 6) (_x30 : ¬ p true 1 4) (_x38 : ¬ p true 3 5) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 0 6 := fun t => c590 h t _x4 h2 h0 h1 h3
  have h5 : ¬ p false 2 4 := fun t => c832 h h0 h2 t _x15 h3 h1
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 0 2 := fun t => c88 h _x4 t h6 h1 h0 h2
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p false 4 6 := fun t => c846 h h0 h2 t _x15 h6 h1
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : ¬ p false 0 5 := fun t => c130 h t _x4 h2 h10 h6 h1
  have h12 : ¬ p false 0 3 := fun t => c248 h _x4 t h3 _x15 h10 h2
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c1012 h h7 h12 h11 h4 h5 t _x19 h9)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p false 2 5 := fun t => c840 h h0 h2 h13 h3 _x15 t
  have h16 : ¬ p true 1 6 := fun t => c217 h h14 h8 _x34 _x41 t _x29
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c1237 h _x28 _x30 _x31 h16 _x33 t _x38 _x39)
  exact c657 h h14 h8 h17 _x42 _x41 h18
theorem c8607 (_x30 : ¬ p true 1 4) (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c8604 h t _x25 _x34 _x42 _x41 _x26 _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 0 2 := fun t => c88 h h2 t h4 h0 h6 h7
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c8605 h t _x30 _x38 h2 _x34 _x42 _x41 _x26 _x29
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c8599 h _x30 h8 _x38 t h10 h2 _x34 _x42 _x41 _x26 _x29
  have h13 : ¬ p false 0 6 := fun t => c590 h t h2 h7 h6 h0 h11
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c8606 h t h12 h10 _x30 _x38 h1 h2 _x34 _x42 h3 h5 _x41 _x29)
  have h17 : ¬ p true 0 1 := fun t => c383 h h15 t h16 _x34 h14 _x42
  have h18 : ¬ p true 1 6 := fun t => c501 h h15 _x26 h14 _x34 h16 t
  have h19 : ¬ p true 3 4 := fun t => c191 h h15 h9 h16 _x29 t _x41
  have h20 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h16 _x34 h14
  exact c1243 h h17 _x30 h5 h18 h20 h19 _x38 h10
theorem c8608 (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c8607 h t _x38 _x25 _x34 _x42 _x41 _x26 _x29)
  have h2 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h1 _x41 _x42
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c8604 h t _x25 _x34 _x42 _x41 _x26 _x29)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p true 1 2 := fun t => c433 h _x26 _x23 t h1 _x41 _x42
  have h12 : ¬ p true 1 6 := fun t => c445 h _x26 _x23 _x34 h1 t _x42
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1249 h t h11 h9 h12 h2 h7 _x38 _x39)
  have h16 : ¬ p false 0 6 := fun t => c362 h t h3 h4 h10 h13 h5
  have h17 : ¬ p false 1 4 := fun t => c248 h h6 h3 h0 h5 h13 t
  have h18 : ¬ p false 2 4 := fun t => c126 h h6 h3 h4 h10 h13 t
  have h19 : ¬ p false 4 5 := fun t => c116 h h6 h3 h8 h13 h10 t
  have h20 : ¬ p false 0 5 := fun t => c368 h t h3 h0 h5 h13 h10
  have h21 : ¬ p false 4 6 := fun t => c236 h h6 h3 h8 h13 h14 t
  have h22 : ¬ p false 0 2 := fun t => c340 h h3 t h5 h14 h10 h4
  have h23 : ¬ p true 3 4 := fun t => c505 h _x26 h15 _x29 t _x41 _x42
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1024 h t h22 h20 h16 h17 h18 h19 h21)
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  exact c178 h h6 h24 h14 h5 h8 h25
theorem c8609 (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c8607 h t _x38 _x25 _x34 _x42 _x41 _x26 _x29)
  have h1 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h0 _x41 _x42
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c8604 h t _x25 _x34 _x42 _x41 _x26 _x29)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p true 0 2 := fun t => c8608 h t _x39 _x38 _x25 _x34 _x42 _x41 _x26 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c292 h h9 t h6 h3 h7 h4
  have h11 : ¬ p false 1 6 := fun t => c340 h h2 h9 h4 t h6 h3
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 1 2 := fun t => c385 h _x26 h12 t _x34 _x41 _x42
  have h15 : ¬ p true 3 4 := fun t => c505 h _x26 h12 _x29 t _x41 _x42
  have h16 : ¬ p true 2 6 := fun t => c397 h _x26 h12 h0 _x34 t _x42
  have h17 : ¬ p true 2 5 := fun t => c423 h _x26 h12 h13 _x41 _x34 t
  exact c1448 h h8 h14 h17 h16 h1 h15 _x38 _x39
theorem c8610 (_x22 : p true 0 1) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 1 2 := fun t => c385 h _x26 _x22 t _x34 _x41 _x42
  have h5 : ¬ p true 4 5 := fun t => c511 h _x26 _x22 _x29 _x39 _x41 t
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  exact c116 h _x4 _x3 h1 h6 h3 h7
theorem c8611 (_x38 : ¬ p true 3 5) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c8604 h t _x25 _x34 _x42 _x41 _x26 _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c8607 h t _x38 _x25 _x34 _x42 _x41 _x26 _x29)
  have h8 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h7 _x41 _x42
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c8609 h t _x38 _x25 _x34 _x42 _x41 _x26 _x29)
  have h11 : ¬ p true 0 1 := fun t => c8610 h t h10 h9 h1 _x34 _x42 _x41 _x26 _x29
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c290 h t h12 h5 h6 h3 h0
  have h14 : ¬ p false 0 2 := fun t => c4881 h h1 h9 h12 t
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  exact c211 h h15 h16 _x34 h7 _x29 h10
theorem c8612 (_x3 : p false 0 3) (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c8611 h t _x25 _x34 _x42 _x41 _x26 _x29)
  have h3 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h2 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 0 1 := fun t => c4853 h _x34 h5 _x3 h4 t
  have h7 : ¬ p true 0 1 := fun t => c8610 h t _x39 _x3 h5 _x34 _x42 _x41 _x26 _x29
  exact c1 h h6 h7
theorem c8613 (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c8611 h t _x25 _x34 _x42 _x41 _x26 _x29)
  have h3 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h2 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c8604 h t _x25 _x34 _x42 _x41 _x26 _x29)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c8612 h t _x39 _x25 _x34 _x42 _x41 _x26 _x29
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c703 h _x26 h10 _x39 _x41 _x34 t
  have h12 : ¬ p true 1 4 := fun t => c553 h _x26 h10 _x29 t _x41 _x42
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : ¬ p false 0 6 := fun t => c470 h t h6 h14 h8 h13 h5
  have h16 : ¬ p false 3 5 := fun t => c88 h h6 h4 h1 t h8 h14
  exact c6727 h h16 h15 _x29
theorem c8614 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c88 h _x4 _x2 _x12 t _x10 _x9
  have h1 : ¬ p false 0 6 := fun t => c250 h t _x4 _x9 _x7 _x12 _x18
  exact c6727 h h0 h1 _x29
theorem c8615 (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c8604 h t _x25 _x34 _x42 _x41 _x26 _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c8611 h t _x25 _x34 _x42 _x41 _x26 _x29)
  have h7 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 h6
  have h8 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h6 t
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : ¬ p true 3 6 := fun t => c8613 h t _x25 _x34 _x42 _x41 _x26 _x29
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c8614 h t h12 h10 h9 h4 h1 h3 _x29
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h14 _x41 _x42
  have h16 : ¬ p true 0 6 := fun t => c615 h t _x26 h6 _x29 h14 _x41
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h19 : ¬ p false 4 5 := fun t => c116 h h4 h17 h1 h9 h3 t
  have h20 : ¬ p false 0 1 := fun t => c4853 h _x34 h4 h17 h10 t
  have h21 : ¬ p false 0 5 := fun t => c368 h t h17 h12 h5 h9 h3
  have h22 : ¬ p false 5 6 := fun t => c316 h h17 h10 h9 h3 t h12
  have h23 : ¬ p false 3 5 := fun t => c314 h h18 h10 h9 h3 t h12
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c7192 h h0 _x25 h20 h7 t _x29 h13 h23)
  have h25 : ¬ p false 1 3 := fun t => c254 h h18 h4 h24 h9 t h12
  have h26 : ¬ p false 1 6 := fun t => c246 h h4 h17 h12 t h9 h24
  exact c1318 h h20 h25 h13 h26 h21 h23 h19 h22
theorem c8616 (_x22 : p true 0 1) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p true 1 2 := fun t => c385 h _x26 _x22 t _x34 _x41 _x42
  have h4 : ¬ p true 3 4 := fun t => c505 h _x26 _x22 _x29 t _x41 _x42
  have h5 : ¬ p true 3 5 := fun t => c509 h h0 _x22 _x29 t _x42 _x41
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  exact c78 h _x4 _x2 h6 h2 h8 h7
theorem c8617 (_x2 : p false 0 2) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c8616 h t _x2 _x4 _x34 _x42 _x41 _x26 _x29
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c4881 h _x4 t h5 _x2
  have h7 : ¬ p false 3 5 := fun t => c292 h _x2 h5 h3 t _x18 _x15
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h7 t _x29)
  have h11 : ¬ p true 1 4 := fun t => c553 h _x26 h8 _x29 t _x41 _x42
  have h12 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 h9
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  exact c250 h h10 _x4 h13 h14 h1 _x18
theorem c8618 (_x1 : p false 0 1) (_x28 : ¬ p true 1 2) (_x4 : p false 0 4) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c8601 h _x39 t _x4 _x34 _x42 _x41 _x26 _x29)
  have h5 : ¬ p false 0 2 := fun t => c8617 h t h4 _x4 h3 _x34 _x42 _x41 _x26 _x29
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t h6
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 h0 h4 h3 t
  have h12 : ¬ p false 4 5 := fun t => c24 h _x4 _x1 h0 h2 h8 t
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c8606 h _x28 h12 _x39 t h7 h4 _x4 _x34 _x42 h1 h10 _x41 _x29)
  have h15 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 h13 _x41 _x42
  have h16 : ¬ p true 1 6 := fun t => c597 h _x26 h9 h13 _x29 t _x42
  have h17 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h14 _x41 _x42
  exact c1249 h h15 _x28 h10 h16 h17 h1 h7 _x39
theorem c8619 (_x28 : ¬ p true 1 2) (_x4 : p false 0 4) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c8601 h _x39 t _x4 _x34 _x42 _x41 _x26 _x29)
  have h4 : ¬ p false 0 2 := fun t => c8617 h t h3 _x4 h2 _x34 _x42 _x41 _x26 _x29
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h11 : ¬ p false 0 1 := fun t => c8618 h t _x28 _x4 _x39 _x34 _x42 _x41 _x26 _x29
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c505 h _x26 h12 _x29 t _x41 _x42
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c140 h t _x4 h14 h1 h10 h9
  have h16 : ¬ p false 4 6 := fun t => c782 h h9 h10 h3 t h14 h7
  have h17 : ¬ p false 4 5 := fun t => c778 h h9 h10 h3 h2 h14 t
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c8606 h _x28 h17 _x39 t h6 h3 _x4 _x34 _x42 h0 h8 _x41 _x29)
  have h20 : ¬ p true 1 6 := fun t => c429 h h5 h12 t _x42 h18 _x34
  have h21 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h19 _x41 _x42
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h24 : ¬ p false 0 6 := fun t => c598 h t _x4 h14 h7 h9 h22
  have h25 : ¬ p false 1 4 := fun t => c240 h _x4 h23 h1 h3 h22 t
  have h26 : ¬ p false 2 4 := fun t => c856 h h22 h9 h7 h14 t h3
  exact c1024 h h11 h4 h15 h24 h25 h26 h17 h16
theorem c8620 (_x4 : p false 0 4) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c8601 h _x39 t _x4 _x34 _x42 _x41 _x26 _x29)
  have h6 : ¬ p false 0 2 := fun t => c8617 h t h5 _x4 h0 _x34 _x42 _x41 _x26 _x29
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c5792 h h3 _x29 t h7
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c8619 h t _x4 _x39 _x34 _x42 _x41 _x26 _x29)
  have h10 : ¬ p true 0 1 := fun t => c385 h _x26 t h9 _x34 _x41 _x42
  have h11 : ¬ p true 1 6 := fun t => c477 h _x26 h1 _x34 h9 t _x42
  have h12 : ¬ p true 1 4 := fun t => c433 h _x26 h7 h9 t _x41 _x42
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c1242 h h10 h12 h4 h11 h2 t h8 _x39)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c1244 h h10 h12 h4 h11 t h2 h8 _x39)
  have h15 : ¬ p true 4 5 := fun t => c71 h _x26 h7 h9 _x29 h13 t
  have h16 : ¬ p true 2 6 := fun t => c685 h _x26 h14 h13 _x34 t _x42
  exact c8516 h h9 h16 _x4 h7 h8 h11 h15 h14 _x34 _x41 _x26 _x29
theorem c8621 (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h1 : ¬ p true 1 6 := fun t => c477 h _x26 h0 _x34 _x28 t _x42
  have h2 : ¬ p true 0 1 := fun t => c385 h _x26 t _x28 _x34 _x41 _x42
  have h3 : ¬ p true 3 5 := fun t => c135 h _x26 h0 _x34 _x28 _x29 t
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c1244 h h2 _x30 h5 h1 t h4 h3 _x39)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c1242 h h2 _x30 h5 h1 h4 t h3 _x39)
  have h8 : ¬ p true 2 6 := fun t => c685 h _x26 h6 h7 _x34 t _x42
  have h9 : ¬ p true 4 5 := fun t => c107 h _x26 h6 _x29 _x28 _x34 t
  have h10 : ¬ p true 0 6 := fun t => c227 h t h6 _x29 _x28 _x34 _x41
  have h11 : ¬ p true 2 5 := fun t => c777 h _x29 _x28 t _x42 _x41 h7
  exact c1891 h h5 h11 h3 h9 h10 h1 h8 _x39
theorem c8622 (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p true 3 5 := fun t => c135 h _x26 h0 _x34 _x28 _x29 t
  have h4 : ¬ p true 1 6 := fun t => c477 h _x26 h0 _x34 _x28 t _x42
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c8621 h t _x28 _x39 _x34 _x42 _x41 _x26 _x29)
  have h8 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h7 _x41 _x42
  have h9 : ¬ p true 0 2 := fun t => c433 h _x26 t _x28 h7 _x41 _x42
  have h10 : ¬ p true 2 6 := fun t => c469 h _x26 h0 h7 _x28 t _x42
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  exact c340 h h11 h12 h13 h6 h2 h5
theorem c8623 (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 _x30 _x41 _x42
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p true 1 2 := fun t => c8622 h t _x39 _x34 _x42 _x41 _x26 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1249 h t h3 h7 _x32 h0 h6 _x38 _x39)
  have h11 : ¬ p true 3 4 := fun t => c505 h _x26 h10 _x29 t _x41 _x42
  have h12 : ¬ p true 2 6 := fun t => c397 h _x26 h10 _x30 _x34 t _x42
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : ¬ p false 4 6 := fun t => c782 h h8 h4 h14 t h13 h2
  have h16 : ¬ p false 4 5 := fun t => c778 h h8 h4 h14 h5 h13 t
  have h17 : ¬ p false 2 4 := fun t => c856 h h9 h8 h2 h13 t h14
  have h18 : ¬ p false 0 5 := fun t => c368 h t h1 h5 h14 h4 h8
  have h19 : ¬ p false 0 6 := fun t => c362 h t h1 h2 h8 h4 h14
  have h20 : ¬ p false 0 2 := fun t => c340 h h1 t h14 h9 h8 h2
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h19 t)
  have h22 : ¬ p true 2 5 := fun t => c395 h h21 h10 _x30 _x34 t _x42
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h24 : ¬ p false 1 4 := fun t => c840 h h8 t h13 h5 h14 h23
  have h25 : ¬ p false 0 1 := fun t => c288 h h1 t h8 h23 h14 h5
  exact c1024 h h25 h20 h18 h19 h24 h17 h16 h15
theorem c8624 (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p true 1 2 := fun t => c8622 h t _x39 _x34 _x42 _x41 _x26 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c8620 h t _x39 _x34 _x42 _x41 _x26 _x29
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 _x30 _x41 _x42
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c8623 h t _x30 _x38 _x39 _x34 _x42 _x41 _x26 _x29)
  have h11 : ¬ p true 3 4 := fun t => c597 h _x26 h5 t _x29 h10 _x42
  have h12 : ¬ p true 0 2 := fun t => c445 h _x26 t _x34 _x30 h10 _x42
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : ¬ p false 4 5 := fun t => c80 h h9 h14 h2 h7 t h13
  have h16 : ¬ p false 0 6 := fun t => c314 h t h14 h2 h7 h0 h4
  have h17 : ¬ p false 5 6 := fun t => c316 h h9 h14 h2 h7 t h4
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c8047 h h12 h1 h8 t h11 h18 _x38 h10 _x39 _x26 _x30)
  have h20 : ¬ p true 2 5 := fun t => c497 h h18 _x26 t _x34 _x30 h10
  have h21 : ¬ p true 0 1 := fun t => c397 h _x26 t _x30 _x34 h19 _x42
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h24 : ¬ p false 1 6 := fun t => c332 h h9 h14 h22 h7 t h4
  have h25 : ¬ p false 2 4 := fun t => c60 h h9 h23 h7 h22 t h13
  have h26 : ¬ p false 1 4 := fun t => c52 h h14 h23 t h13 h0 h22
  have h27 : ¬ p false 2 6 := fun t => c288 h h9 h23 h7 h22 t h4
  exact c1830 h h3 h26 h25 h15 h16 h24 h27 h17
theorem c8625 (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c8624 h t _x38 _x39 _x34 _x42 _x41 _x26 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p true 1 2 := fun t => c8622 h t _x39 _x34 _x42 _x41 _x26 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c8620 h t _x39 _x34 _x42 _x41 _x26 _x29
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1259 h t h2 h0 h8 _x24 h6 _x38 _x39)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c1239 h h2 h0 h8 t _x24 h6 _x38 _x39)
  have h13 : ¬ p true 3 4 := fun t => c505 h _x26 h11 _x29 t _x41 _x42
  have h14 : ¬ p true 2 5 := fun t => c423 h _x26 h11 h12 _x41 _x34 t
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : ¬ p false 5 6 := fun t => c774 h h1 h3 h16 t h5 h15
  have h18 : ¬ p false 0 5 := fun t => c122 h t h10 h15 h1 h3 h16
  have h19 : ¬ p false 0 2 := fun t => c100 h h10 t h16 h9 h1 h15
  have h20 : ¬ p false 2 6 := fun t => c840 h h9 h1 h15 h5 t h16
  have h21 : ¬ p false 4 6 := fun t => c848 h h9 h1 t h5 h7 h16
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h23 : ¬ p true 4 5 := fun t => c429 h h22 h11 h12 _x42 t _x34
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h25 : ¬ p false 1 6 := fun t => c842 h t h1 h24 h16 h7 h5
  have h26 : ¬ p false 0 1 := fun t => c32 h h10 t h3 h16 h24 h15
  exact c1124 h h26 h19 h4 h18 h25 h20 h21 h17
theorem c8626 (_x32 : p true 1 6) (_x24 : p true 0 3) (_x7 : p false 1 2) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c561 h _x25 _x24 _x29 _x32 _x42 t
  have h1 : ¬ p true 3 4 := fun t => c597 h _x26 _x25 t _x29 _x32 _x42
  have h2 : ¬ p true 2 6 := fun t => c233 h _x25 _x24 _x29 _x32 t _x34
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  exact c778 h _x10 _x7 h5 _x18 h4 h3
theorem c8627 (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c8622 h t _x39 _x34 _x42 _x41 _x26 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h9 : ¬ p true 1 4 := fun t => c8624 h t _x38 _x39 _x34 _x42 _x41 _x26 _x29
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c8625 h t _x38 _x39 _x34 _x42 _x41 _x26 _x29)
  have h12 : ¬ p true 1 6 := fun t => c8626 h t h11 h1 h2 h3 _x34 _x42 h7 _x26 _x29
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c1237 h h0 h9 h6 h12 h4 t _x38 _x39)
  have h15 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 h14 _x41 _x42
  have h16 : ¬ p true 2 6 := fun t => c685 h _x26 h11 h14 _x34 t _x42
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : ¬ p false 0 6 := fun t => c290 h t h17 h7 h8 h5 h18
  have h20 : ¬ p false 0 5 := fun t => c298 h t h17 h13 h18 h5 h8
  have h21 : ¬ p false 4 6 := fun t => c846 h h7 h10 t h18 h5 h8
  have h22 : ¬ p false 2 4 := fun t => c832 h h7 h10 t h18 h2 h8
  have h23 : ¬ p false 4 5 := fun t => c780 h h10 h1 h18 h2 h8 t
  have h24 : ¬ p false 0 2 := fun t => c292 h t h17 h7 h8 h2 h18
  have h25 : p true 0 6 := Classical.byContradiction (fun t => c6 h h19 t)
  have h26 : ¬ p true 2 5 := fun t => c683 h h25 h11 h14 _x34 t _x42
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h26)
  have h28 : ¬ p false 3 4 := fun t => c840 h h7 h10 t h2 h18 h27
  have h29 : ¬ p false 0 3 := fun t => c288 h t h17 h7 h27 h18 h2
  exact c1012 h h24 h29 h20 h19 h22 h28 h23 h21
theorem c8628 (_x24 : p true 0 3) (_x38 : p true 3 5) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c509 h _x25 t _x29 _x38 _x42 _x41
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c5792 h h3 _x29 _x38 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c296 h h7 h1 h5 t _x18 h3
  have h9 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 _x38
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c328 h t h7 h3 _x18 h10 h5
  have h12 : ¬ p true 1 4 := fun t => c553 h _x26 _x24 _x29 t _x41 _x42
  have h13 : ¬ p true 0 6 := fun t => c6697 h _x24 _x25 _x42 _x26 h0 h3 h6 _x38 t _x29
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h16 : ¬ p false 4 6 := fun t => c176 h h7 h1 h14 t _x18 h3
  have h17 : ¬ p false 2 5 := fun t => c286 h h15 h1 h5 t h3 _x18
  have h18 : ¬ p false 2 4 := fun t => c166 h h15 h1 h14 t h3 _x18
  exact c2147 h h10 h17 h18 h8 h11 h5 h16 _x4 h15 h7 h3 h14
theorem c8629 (_x9 : p false 1 4) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 _x38 t
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p false 2 5 := fun t => c332 h _x3 h1 t _x10 _x11 _x18
  have h3 : ¬ p false 5 6 := fun t => c296 h h1 _x1 _x10 t _x18 _x12
  have h4 : ¬ p false 0 5 := fun t => c328 h t h1 _x12 _x18 _x11 _x10
  have h5 : ¬ p false 4 6 := fun t => c176 h h1 _x1 _x9 t _x18 _x12
  have h6 : ¬ p false 2 4 := fun t => c212 h _x3 h1 t _x9 _x11 _x18
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c4960 h _x38 h5 h2 t _x3 h1 _x1)
  have h8 : ¬ p false 0 6 := fun t => c2147 h _x11 h2 h6 h3 h4 _x10 h5 _x4 t h1 _x12 _x9
  have h9 : ¬ p false 3 5 := fun t => c292 h h1 _x1 _x10 t _x18 h7
  exact c6727 h h9 h8 _x29
theorem c8630 (_x39 : ¬ p true 3 6) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p false 0 4 := fun t => c8620 h t _x39 _x34 _x42 _x41 _x26 _x29
  have h7 : ¬ p true 1 2 := fun t => c8622 h t _x39 _x34 _x42 _x41 _x26 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c8627 h t _x39 _x34 _x42 _x41 _x26 _x29)
  have h10 : ¬ p true 1 6 := fun t => c607 h _x26 h0 _x41 t _x29 h9
  have h11 : ¬ p true 0 1 := fun t => c509 h h0 t _x29 h9 _x42 _x41
  have h12 : ¬ p true 0 2 := fun t => c5792 h h2 _x29 h9 t
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h16 : ¬ p false 0 5 := fun t => c328 h t h15 h2 h5 h13 h4
  have h17 : ¬ p false 5 6 := fun t => c296 h h15 h14 h4 t h5 h2
  have h18 : ¬ p true 0 3 := fun t => c8628 h t h9 h6 h5 h0 _x42 _x41 _x26 _x29
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c332 h h19 h15 t h4 h13 h5
  have h21 : ¬ p false 1 4 := fun t => c8629 h t h19 h14 h13 h9 h6 h5 h2 h4 _x29
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h23 : ¬ p true 0 6 := fun t => c587 h t h0 h22 _x29 h9 _x42
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h23)
  have h25 : ¬ p false 3 5 := fun t => c314 h h24 h15 h8 h4 t h5
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c2261 h t h6 h21 h17 h25 h19 h15 h16 h13 h8 h20)
  exact c8093 h h14 h19 h13 h8 h26 h24 h25 h15 h2 h21 h5
theorem c8631 (_x38 : p true 3 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c8630 h t _x34 _x42 _x41 _x26 _x29)
  have h2 : ¬ p true 1 4 := fun t => c589 h _x26 h0 t _x29 h1 _x42
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c607 h _x26 h0 _x41 t _x29 _x38
  have h9 : ¬ p true 2 6 := fun t => c713 h _x26 h0 _x34 t h1 _x38
  have h10 : ¬ p true 0 1 := fun t => c509 h h0 t _x29 _x38 _x42 _x41
  have h11 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 _x38 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h16 : ¬ p true 0 3 := fun t => c2156 h h4 h8 h6 t h10 h0 h11 h2 h9 h1 _x42
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c1194 h h10 h2 h6 h8 h11 h4 t h9)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : ¬ p true 0 6 := fun t => c711 h t h0 _x34 h17 _x38 h1
  have h20 : ¬ p false 0 4 := fun t => c4853 h _x34 t h18 h15 h14
  have h21 : ¬ p false 5 6 := fun t => c294 h h18 h14 h7 t h13 h5
  have h22 : ¬ p false 0 5 := fun t => c360 h t h18 h5 h13 h12 h7
  have h23 : ¬ p false 4 6 := fun t => c174 h h18 h14 h3 t h13 h5
  have h24 : ¬ p false 3 5 := fun t => c340 h h18 h15 h13 h12 h7 t
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h26 : ¬ p false 2 5 := fun t => c7133 h _x29 h5 t h14 h3 h23 h18 h24 h22 h15
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c2147 h h12 h26 t h21 h22 h7 h23 h20 h25 h15 h5 h3)
  exact c238 h h25 h18 h5 h27 h3 h12
theorem c8632 (_x11 : p false 1 6) (_x2 : p false 0 2) (_x24 : ¬ p true 0 3) (_x4 : ¬ p false 0 4) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 2 4 := fun t => c92 h h1 _x2 t h4 h3 h0
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c326 h t _x2 h7 h0 h3 _x11
  have h9 : ¬ p false 2 6 := fun t => c340 h h1 _x2 t _x11 h3 h0
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : ¬ p true 1 2 := fun t => c255 h h10 _x25 _x34 t _x29 _x39
  have h13 : ¬ p true 0 1 := fun t => c163 h _x25 t _x29 _x39 h11 _x34
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c1261 h h13 h12 _x30 h2 _x24 h6 t _x38)
  have h17 : ¬ p false 4 5 := fun t => c76 h h1 _x2 h14 h4 t h0
  have h18 : ¬ p false 5 6 := fun t => c320 h h1 _x2 h14 _x11 t h0
  have h19 : ¬ p true 2 5 := fun t => c733 h h10 _x26 t _x34 h16 _x39
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c100 h h1 _x2 h20 h3 h4 t
  have h22 : ¬ p false 3 6 := fun t => c304 h _x2 h15 _x11 t h0 h20
  exact c1818 h _x4 h5 h21 h17 h8 h9 h22 h18
theorem c8633 (_x2 : p false 0 2) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c8630 h t _x34 _x42 _x41 _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c589 h _x26 h1 t _x29 h2 _x42
  have h4 : ¬ p true 3 5 := fun t => c8631 h t _x34 _x42 _x41 _x26 _x29
  have h5 : ¬ p false 0 4 := fun t => c8605 h h2 h3 h4 t _x34 _x42 _x41 _x26 _x29
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h8 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : ¬ p false 1 6 := fun t => c8632 h t _x2 _x24 h5 h4 h3 h2 h1 _x34 _x41 _x26 _x29
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c477 h _x26 h1 _x34 t h11 _x42
  have h13 : ¬ p true 3 4 := fun t => c597 h _x26 h1 t _x29 h11 _x42
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1261 h t h12 h3 h9 _x24 h8 h13 h4)
  have h16 : ¬ p false 4 5 := fun t => c76 h h0 _x2 h14 h7 t h6
  have h17 : ¬ p true 4 5 := fun t => c511 h _x26 h15 _x29 h2 _x41 t
  exact c19 h h16 h17
theorem c8634 (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c8631 h t _x34 _x42 _x41 _x26 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c8630 h t _x34 _x42 _x41 _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c589 h _x26 h1 t _x29 h2 _x42
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : ¬ p false 0 2 := fun t => c8633 h t _x24 _x34 _x42 _x41 _x26 _x29
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c193 h h1 h7 t _x29 h2 _x41
  have h9 : ¬ p true 3 4 := fun t => c637 h _x26 h7 _x34 t h2 _x42
  have h10 : ¬ p true 0 1 := fun t => c165 h h7 t _x29 h2 _x41 _x34
  exact c1261 h h10 h8 h3 h5 _x24 h4 h9 h0
theorem c8635 (_x2 : ¬ p false 0 2) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c8630 h t _x34 _x42 _x41 _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c8634 h t _x34 _x42 _x41 _x26 _x29)
  have h2 : ¬ p true 2 5 := fun t => c703 h _x26 h1 h0 _x41 _x34 t
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c589 h _x26 h4 t _x29 h0 _x42
  have h6 : ¬ p true 3 5 := fun t => c8631 h t _x34 _x42 _x41 _x26 _x29
  have h7 : ¬ p false 0 4 := fun t => c8605 h h0 h5 h6 t _x34 _x42 _x41 _x26 _x29
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h10 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h13 : ¬ p true 1 2 := fun t => c193 h h4 h12 t _x29 h0 _x41
  have h14 : ¬ p true 3 4 := fun t => c637 h _x26 h12 _x34 t h0 _x42
  have h15 : ¬ p true 0 1 := fun t => c165 h h12 t _x29 h0 _x41 _x34
  have h16 : ¬ p true 4 5 := fun t => c641 h h1 h12 _x34 t _x42 h0
  have h17 : ¬ p true 1 6 := fun t => c217 h h1 h12 _x34 _x41 t _x29
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h23 : ¬ p false 4 6 := fun t => c766 h h22 h18 h3 h8 h19 t
  have h24 : ¬ p false 0 5 := fun t => c50 h t h20 h9 h19 h11 h3
  have h25 : ¬ p false 2 6 := fun t => c838 h h22 h9 h19 h8 h3 t
  have h26 : ¬ p false 5 6 := fun t => c834 h h22 h9 h19 h11 h3 t
  have h27 : ¬ p false 0 3 := fun t => c32 h t h20 h18 h3 h21 h19
  have h28 : ¬ p false 3 6 := fun t => c842 h h22 h9 h21 h3 h11 t
  exact c1112 h _x2 h27 h7 h24 h25 h28 h23 h26
theorem c8636 (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c8635 h t _x34 _x42 _x41 _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c8634 h t _x34 _x42 _x41 _x26 _x29)
  have h2 : ¬ p true 3 5 := fun t => c8631 h t _x34 _x42 _x41 _x26 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c8630 h t _x34 _x42 _x41 _x26 _x29)
  have h6 : ¬ p true 1 4 := fun t => c589 h _x26 h4 t _x29 h5 _x42
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h12 : ¬ p false 4 5 := fun t => c56 h h0 h11 h7 t h3 h9
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c699 h _x26 h1 h5 t _x34 h13
  have h15 : ¬ p true 0 2 := fun t => c641 h h1 t _x34 h13 _x42 h5
  have h16 : ¬ p true 1 6 := fun t => c561 h h4 h1 _x29 t _x42 h13
  exact c2156 h h8 h16 h10 h1 _x22 h4 h15 h6 h14 h5 _x42
theorem c8637 (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c8615 h t _x34 _x42 _x41 _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c8630 h t _x34 _x42 _x41 _x26 _x29)
  have h6 : ¬ p true 1 4 := fun t => c589 h _x26 h4 t _x29 h5 _x42
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p true 3 5 := fun t => c8631 h t _x34 _x42 _x41 _x26 _x29
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c8605 h h5 h6 h8 t _x34 _x42 _x41 _x26 _x29
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c8634 h t _x34 _x42 _x41 _x26 _x29)
  have h12 : ¬ p true 2 5 := fun t => c703 h _x26 h11 h5 _x41 _x34 t
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c8635 h t _x34 _x42 _x41 _x26 _x29)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c8636 h t _x34 _x42 _x41 _x26 _x29)
  have h16 : ¬ p true 1 2 := fun t => c385 h _x26 h15 t _x34 _x41 _x42
  have h17 : ¬ p true 3 4 := fun t => c505 h _x26 h15 _x29 t _x41 _x42
  have h18 : ¬ p true 4 5 := fun t => c511 h _x26 h15 _x29 h5 _x41 t
  have h19 : ¬ p true 2 6 := fun t => c163 h h4 h15 _x29 h5 t _x34
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h24 : ¬ p false 0 3 := fun t => c100 h t h14 h13 h3 h7 h21
  have h25 : ¬ p false 0 5 := fun t => c86 h t h14 h1 h21 h7 h3
  have h26 : ¬ p false 0 1 := fun t => c52 h h14 t h7 h21 h9 h13
  have h27 : ¬ p false 3 6 := fun t => c780 h h7 h20 h23 t h9 h22
  have h28 : ¬ p false 1 6 := fun t => c844 h t h7 h22 h9 h1 h23
  have h29 : ¬ p false 4 6 := fun t => c846 h h3 h7 t h23 h1 h9
  have h30 : ¬ p false 5 6 := fun t => c786 h h7 h20 h23 t h9 h21
  exact c1118 h h26 h24 h10 h25 h28 h27 h29 h30
theorem c8638 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c844 h t _x9 _x19 _x17 _x12 _x15
  have h1 : ¬ p false 4 6 := fun t => c846 h _x10 _x9 t _x15 _x12 _x17
  have h2 : ¬ p false 5 6 := fun t => c836 h _x10 _x9 _x16 _x12 _x15 t
  have h3 : ¬ p false 3 6 := fun t => c832 h _x10 _x9 _x13 _x15 t _x17
  exact c1118 h _x1 _x3 _x4 _x5 h0 h3 h1 h2
theorem c8639 (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1120 h _x1 _x3 _x4 _x5 _x11 _x15 t _x21)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1119 h _x1 _x3 _x4 _x5 _x11 _x15 t _x21)
  exact c848 h _x10 _x9 h1 h0 _x12 _x14
theorem c8640 (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c8639 h t _x11 _x14 _x15 _x3 _x4 _x1 _x5 _x9 _x12 _x10)
  have h1 : ¬ p false 3 6 := fun t => c752 h _x9 _x7 _x12 t h0 _x19
  have h2 : ¬ p false 4 6 := fun t => c744 h _x10 _x7 _x12 _x16 t h0
  exact c1121 h _x1 _x3 _x4 _x5 _x11 _x15 h1 h2
theorem c8641 (_x17 : p false 3 5) (_x22 : p true 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c505 h _x26 _x22 _x29 t _x41 _x42
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c511 h _x26 _x22 _x29 _x39 _x41 t
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c68 h _x2 t h5 h7 h3 h1
  have h9 : ¬ p true 1 4 := fun t => c553 h _x26 _x24 _x29 t _x41 _x42
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c86 h t _x2 h1 h3 h10 h5
  have h12 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c88 h t _x2 h1 _x17 h5 h10
  have h15 : ¬ p false 0 3 := fun t => c92 h t _x2 h13 h10 h5 _x17
  have h16 : ¬ p false 2 6 := fun t => c8638 h t h15 h14 _x17 h8 h11 h7 h3 h10 h13 h1 h5
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c349 h _x26 _x24 _x29 t h17 _x42
  have h19 : ¬ p true 2 5 := fun t => c283 h _x26 _x22 _x29 _x39 h17 t
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h18)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c8640 h t h21 h20 h16 h15 h14 h8 h11 h7 h3 h10 h1 h5)
  have h23 : ¬ p false 3 6 := fun t => c842 h h22 h10 h7 h21 h1 t
  have h24 : ¬ p false 4 6 := fun t => c766 h h22 h20 h21 _x17 h3 t
  have h25 : ¬ p false 5 6 := fun t => c834 h h22 h10 h3 h1 h21 t
  exact c1117 h h8 h15 h14 h11 h16 h23 h24 h25
theorem c8642 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 _x38 t
  have h3 : ¬ p true 4 5 := fun t => c511 h _x26 _x22 _x29 _x39 _x41 t
  have h4 : ¬ p true 1 4 := fun t => c553 h _x26 _x24 _x29 t _x41 _x42
  have h5 : ¬ p true 1 2 := fun t => c349 h _x26 _x24 _x29 t _x36 _x42
  have h6 : ¬ p true 2 5 := fun t => c283 h _x26 _x22 _x29 _x39 _x36 t
  exact c6554 h _x42 _x41 h6 h3 h5 h0 h4 _x26 _x22 h2 _x38 _x29
theorem c8643 (_x22 : p true 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c553 h _x26 _x24 _x29 t _x41 _x42
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 3 4 := fun t => c505 h _x26 _x22 _x29 t _x41 _x42
  have h5 : ¬ p true 4 5 := fun t => c511 h _x26 _x22 _x29 _x39 _x41 t
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h8 : ¬ p false 3 5 := fun t => c8641 h t _x22 _x2 _x24 _x39 _x42 _x41 _x26 _x29
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h8 t _x29)
  have h11 : ¬ p true 0 4 := fun t => c509 h t _x22 _x29 h9 _x42 _x41
  have h12 : ¬ p true 0 2 := fun t => c5792 h h3 _x29 h9 t
  have h13 : ¬ p false 1 6 := fun t => c206 h h10 _x2 h3 h6 h1 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c8642 h t h9 _x22 _x24 _x39 _x42 _x41 _x26 _x29
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c6540 h _x41 h5 t h15 h14 h2 h0 _x26 _x22 h12 h9 _x29)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c8203 h h10 _x22 h2 h7 h12 h15 _x39 t h11 _x41 _x26 _x29)
  exact c367 h _x26 _x24 _x39 h14 h17 h16
theorem c8645 (_x15 : p false 2 6) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c5348 h _x9 _x15 t _x1 _x13 _x41 _x6 _x42 _x12 _x38
  have h1 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 _x10 t _x13 _x15
  exact c19 h h1 h0
theorem c8646 (_x35 : p true 2 5) (_x36 : p true 2 6) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x9 : p false 1 4) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c689 h _x26 _x24 t _x41 _x36 _x35
  have h3 : ¬ p true 1 6 := fun t => c353 h _x26 _x24 _x29 t _x36 _x35
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  exact c206 h _x6 _x2 h1 h4 _x9 h5
theorem c8647 (_x17 : ¬ p false 3 5) (_x22 : ¬ p true 0 1) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : ¬ p true 1 4 := fun t => c553 h _x26 _x24 _x29 t _x41 _x42
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h11 : ¬ p true 0 2 := fun t => c5792 h h6 _x29 h9 t
  have h12 : ¬ p false 2 6 := fun t => c8645 h t h10 h9 h0 h2 h4 _x42 h6 h8 _x41
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c8646 h t h13 h10 _x2 h2 _x24 _x41 _x26 _x29
  have h15 : ¬ p true 1 2 := fun t => c349 h _x26 _x24 _x29 t h13 _x42
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c1196 h _x22 h1 h7 t h11 h5 h3 h14)
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h19 : ¬ p true 0 4 := fun t => c607 h _x26 t _x41 h17 _x29 h9
  have h20 : ¬ p true 4 5 := fun t => c559 h _x26 _x24 _x29 h17 _x41 t
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  exact c5444 h h16 h21 h12 h8 h2 h10 h22 h0 h18 h6
theorem c8648 (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c689 h _x26 _x24 _x37 _x41 _x36 t
  have h1 : ¬ p true 0 2 := fun t => c659 h _x26 t _x36 _x39 _x37 _x40
  exact c1196 h _x22 _x30 _x31 _x32 h1 _x33 _x34 h0
theorem c8649 (_x2 : p false 0 2) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c553 h _x26 _x24 _x29 t _x41 _x42
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p true 0 1 := fun t => c8643 h t _x2 _x24 _x39 _x42 _x41 _x26 _x29
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c8647 h t h8 _x2 _x24 _x42 _x41 _x26 _x29)
  have h11 : ¬ p false 0 4 := fun t => c88 h t _x2 h5 h10 h7 h1
  have h12 : ¬ p false 3 4 := fun t => c64 h _x2 h9 h7 h10 t h3
  have h13 : ¬ p false 4 5 := fun t => c56 h _x2 h9 h1 t h10 h5
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h17 : ¬ p true 1 6 := fun t => c597 h _x26 h14 h15 _x29 t _x42
  have h18 : ¬ p true 2 6 := fun t => c8648 h t h17 h16 h15 h8 h0 _x24 _x39 h2 h4 h6 _x41 _x26
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c1195 h h8 h0 h6 h17 t h4 h2 h18)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c1192 h h8 h0 h6 h17 h4 h2 t h18)
  exact c655 h h14 h19 h20 _x42 _x39 h15
theorem c8650 (_x35 : p true 2 5) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c657 h _x24 _x23 _x35 _x42 _x41 t
  have h1 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 _x35 _x42 t _x29
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  exact c856 h h3 _x10 _x17 h2 _x13 _x15
theorem c8651 (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x17 : p false 3 5) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1192 h t _x30 h5 _x32 h4 h3 _x35 _x36)
  have h8 : ¬ p false 3 4 := fun t => c838 h h6 h2 t _x17 h0 h1
  have h9 : ¬ p true 3 4 := fun t => c505 h _x26 h7 _x29 t _x41 _x42
  exact c16 h h8 h9
theorem c8652 (_x37 : p true 3 4) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 _x37 _x41 _x42
  have h7 : ¬ p true 0 4 := fun t => c597 h _x26 t _x37 _x29 _x32 _x42
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  exact c62 h h9 h8 h5 _x17 h3 h1
theorem c8653 (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c46 h t _x1 _x9 _x13 _x12 _x17
  have h1 : ¬ p false 0 4 := fun t => c62 h t _x1 _x10 _x17 _x12 _x13
  have h2 : ¬ p false 0 3 := fun t => c48 h t _x1 _x9 _x13 _x14 _x17
  exact c1113 h _x2 h2 h1 h0 _x11 _x18 _x20 _x21
theorem c8654 (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c1133 h _x1 _x2 t _x4 _x11 _x18 _x20 _x21)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1123 h _x1 _x2 _x4 t _x11 _x18 _x20 _x21)
  exact c122 h h1 h0 _x16 _x9 _x7 _x14
theorem c8655 (_x36 : ¬ p true 2 6) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p true 1 4 := fun t => c553 h _x26 _x24 _x29 t _x41 _x42
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : ¬ p false 4 6 := fun t => c846 h h10 h6 t h11 h1 h4
  have h13 : ¬ p false 3 6 := fun t => c832 h h10 h6 h8 h11 t h4
  have h14 : ¬ p true 2 5 := fun t => c8650 h t h11 h4 h2 _x24 h8 _x42 h10 _x41 _x29
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c8651 h t h14 _x36 h4 h5 _x42 _x41 _x26 _x29)
  have h17 : ¬ p true 4 5 := fun t => c559 h _x26 _x24 _x29 h16 _x41 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c844 h t h6 h18 h4 h1 h11
  have h20 : ¬ p true 3 4 := fun t => c8652 h t h16 h4 _x42 _x41 _x26 _x29
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c836 h h10 h6 h21 h1 h11 t
  have h23 : ¬ p false 0 1 := fun t => c8653 h t h22 h19 h15 h13 h12 h4 _x2 h6 h8 h1 h10
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c8654 h t h23 h22 h21 h19 h15 h13 h12 _x7 _x2 h6)
  have h25 : ¬ p false 0 5 := fun t => c130 h t h24 h6 _x7 h1 h4
  have h26 : ¬ p false 0 3 := fun t => c126 h h24 t h4 h10 _x7 h8
  exact c1128 h h23 _x2 h26 h25 h19 h13 h12 h22
theorem c8656 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c846 h _x10 _x9 t _x15 _x12 _x17
  have h1 : ¬ p false 3 6 := fun t => c832 h _x10 _x9 _x13 _x15 t _x17
  have h2 : ¬ p false 5 6 := fun t => c836 h _x10 _x9 _x16 _x12 _x15 t
  have h3 : ¬ p false 1 6 := fun t => c856 h t _x10 _x17 _x16 _x13 _x15
  exact c1128 h _x1 _x2 _x3 _x5 h3 h1 h0 h2
theorem c8657 (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1130 h _x1 _x2 _x3 _x5 _x11 _x15 t _x21)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1129 h _x1 _x2 _x3 _x5 _x11 _x15 t _x21)
  exact c848 h _x10 _x9 h1 h0 _x12 _x14
theorem c8658 (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c8657 h t _x11 _x15 _x3 _x5 _x1 _x14 _x2 _x9 _x12 _x10)
  have h1 : ¬ p false 3 6 := fun t => c752 h _x9 _x7 _x12 t h0 _x19
  have h2 : ¬ p false 4 6 := fun t => c744 h _x10 _x7 _x12 _x16 t h0
  exact c1131 h _x1 _x2 _x3 _x5 _x11 _x15 h1 h2
theorem c8659 (_x4 : p false 0 4) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c130 h t _x4 _x9 _x7 _x12 _x17
  have h1 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 _x7 _x13
  have h2 : ¬ p false 2 6 := fun t => c8656 h t h1 h0 _x1 _x16 _x17 _x2 _x9 _x13 _x12 _x10
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c8658 h t h2 h1 h0 _x19 _x1 _x16 _x14 _x7 _x2 _x9 _x12 _x10)
  have h4 : ¬ p false 3 6 := fun t => c842 h h3 _x9 _x19 _x14 _x12 t
  have h5 : ¬ p false 4 6 := fun t => c766 h h3 _x7 _x14 _x17 _x16 t
  have h6 : ¬ p false 5 6 := fun t => c834 h h3 _x9 _x16 _x12 _x14 t
  exact c1127 h _x1 _x2 h1 h0 h2 h4 h5 h6
theorem c8660 (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c842 h _x11 _x9 _x19 _x14 _x12 t
  have h1 : ¬ p false 4 6 := fun t => c766 h _x11 _x7 _x14 _x17 _x16 t
  have h2 : ¬ p false 5 6 := fun t => c834 h _x11 _x9 _x16 _x12 _x14 t
  exact c2457 h _x2 h1 _x9 _x17 _x15 h2 h0 _x19 _x12 _x7 _x10 _x16 _x13
theorem c8661 (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c1135 h _x1 _x2 t _x4 _x11 _x15 _x18 _x21)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c1125 h _x1 _x2 _x4 t _x11 _x15 _x18 _x21)
  exact c122 h h1 h0 _x16 _x9 _x7 _x14
theorem c8662 (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c8661 h t _x21 _x11 _x15 _x4 _x1 _x16 _x14 _x7 _x2 _x9)
  have h1 : ¬ p false 4 6 := fun t => c848 h _x10 _x9 t h0 _x12 _x14
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c1134 h _x1 _x2 t _x4 _x11 _x15 h1 _x21)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c1124 h _x1 _x2 _x4 t _x11 _x15 h1 _x21)
  exact c122 h h3 h2 _x16 _x9 _x7 _x14
theorem c8663 (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c8659 h t _x19 _x1 _x16 _x14 _x7 _x17 _x2 _x9 _x13 _x12 _x10
  have h1 : ¬ p false 1 6 := fun t => c8660 h t _x15 _x19 _x16 _x14 _x7 _x17 _x2 _x9 _x13 _x12 _x10
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c8662 h t h1 _x15 h0 _x1 _x16 _x14 _x7 _x2 _x9 _x12 _x10)
  have h3 : ¬ p false 3 6 := fun t => c752 h _x9 _x7 _x12 t h2 _x19
  have h4 : ¬ p false 4 6 := fun t => c744 h _x10 _x7 _x12 _x16 t h2
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c1136 h _x1 _x2 t h0 h1 _x15 h3 h4)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c1126 h _x1 _x2 h0 t h1 _x15 h3 h4)
  exact c122 h h6 h5 _x16 _x9 _x7 _x14
theorem c8664 (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c8659 h t _x19 _x1 _x16 _x14 _x7 _x17 _x2 _x9 _x13 _x12 _x10
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c8663 h t _x19 _x1 _x16 _x14 _x7 _x17 _x2 _x9 _x13 _x12 _x10)
  have h2 : ¬ p false 4 6 := fun t => c846 h _x10 _x9 t h1 _x12 _x17
  have h3 : ¬ p false 3 6 := fun t => c832 h _x10 _x9 _x13 h1 t _x17
  have h4 : ¬ p false 5 6 := fun t => c836 h _x10 _x9 _x16 _x12 h1 t
  have h5 : ¬ p false 1 6 := fun t => c856 h t _x10 _x17 _x16 _x13 h1
  exact c8654 h h0 _x1 h4 _x16 h5 _x14 h3 h2 _x7 _x2 _x9
theorem c8665 (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t h2
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 4 5 := fun t => c511 h _x26 h7 _x29 _x39 _x41 t
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  exact c8664 h h9 _x1 h6 _x16 _x14 _x7 h4 _x2 _x9 _x13 h1
theorem c8666 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c846 h _x10 _x9 t _x15 _x12 _x17
  have h1 : ¬ p false 3 6 := fun t => c832 h _x10 _x9 _x13 _x15 t _x17
  have h2 : ¬ p false 5 6 := fun t => c836 h _x10 _x9 _x16 _x12 _x15 t
  have h3 : ¬ p false 1 6 := fun t => c856 h t _x10 _x17 _x16 _x13 _x15
  exact c1113 h _x2 _x3 _x4 _x5 h3 h1 h0 h2
theorem c8667 (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c1114 h _x2 _x3 _x4 _x5 _x11 _x15 t _x21)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1115 h _x2 _x3 _x4 _x5 _x11 _x15 t _x21)
  exact c750 h _x10 _x7 _x12 h1 h0 _x19
theorem c8668 (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c8666 h t _x3 _x4 _x5 _x16 _x17 _x2 _x9 _x13 _x12 _x10
  have h1 : ¬ p false 1 6 := fun t => c8660 h t h0 _x19 _x16 _x14 _x7 _x17 _x2 _x9 _x13 _x12 _x10
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c8667 h t h1 _x19 h0 _x3 _x4 _x5 _x7 _x2 _x12 _x10)
  have h3 : ¬ p false 3 6 := fun t => c752 h _x9 _x7 _x12 t h2 _x19
  have h4 : ¬ p false 4 6 := fun t => c744 h _x10 _x7 _x12 _x16 t h2
  exact c1116 h _x2 _x3 _x4 _x5 h1 h0 h3 h4
theorem c8669 (_x16 : p false 3 4) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8649 h t _x24 _x39 _x42 _x41 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 1 2 := fun t => c313 h _x26 h1 t _x29 _x39 _x42
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h5 _x29 t h1
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c553 h _x26 _x24 _x29 t _x41 _x42
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c8665 h t _x16 _x14 h3 h0 h9 _x39 h11 _x41 _x26 _x29)
  have h15 : ¬ p false 0 5 := fun t => c46 h t h14 h9 h11 h5 h7
  have h16 : ¬ p false 0 4 := fun t => c62 h t h14 h13 h7 h5 h11
  have h17 : ¬ p false 0 3 := fun t => c48 h t h14 h9 h11 _x14 h7
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : ¬ p false 2 6 := fun t => c8666 h t h17 h16 h15 _x16 h7 h0 h9 h11 h5 h13
  have h20 : ¬ p false 4 5 := fun t => c8668 h t h17 h16 h15 _x16 _x14 h3 h7 h0 h9 h11 h5 h13
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c561 h h18 _x24 _x29 t _x42 h21
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : ¬ p false 4 6 := fun t => c766 h h23 h3 _x14 h7 _x16 t
  have h25 : ¬ p false 5 6 := fun t => c834 h h23 h9 _x16 h5 _x14 t
  have h26 : ¬ p false 3 6 := fun t => c830 h h23 h9 h11 _x14 h7 t
  exact c2456 h h17 h0 h24 h9 h7 h19 h25 h26 h5 h3 h13 _x16 h11
theorem c8670 (_x14 : p false 2 5) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c8649 h t _x24 _x39 _x42 _x41 _x26 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p true 1 2 := fun t => c313 h _x26 h1 t _x29 _x39 _x42
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c8655 h t h3 h0 _x24 _x42 _x41 _x26 _x29)
  have h5 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c5792 h h6 _x29 t h1
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 1 4 := fun t => c553 h _x26 _x24 _x29 t _x41 _x42
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c8669 h t _x14 _x24 _x39 _x42 _x41 _x26 _x29
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 h16 _x41 _x42
  have h18 : ¬ p true 4 5 := fun t => c659 h _x26 h1 h4 _x39 h16 t
  have h19 : ¬ p true 1 6 := fun t => c8652 h h16 t h8 _x42 _x41 _x26 _x29
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h23 : ¬ p false 0 5 := fun t => c46 h t h20 h10 h12 h6 h8
  have h24 : ¬ p false 0 4 := fun t => c62 h t h20 h14 h8 h6 h12
  have h25 : ¬ p false 0 3 := fun t => c48 h t h20 h10 h12 _x14 h8
  have h26 : ¬ p false 3 6 := fun t => c842 h h22 h10 h21 _x14 h6 t
  have h27 : ¬ p false 2 6 := fun t => c844 h h22 h10 h21 h8 h6 t
  have h28 : ¬ p false 4 6 := fun t => c746 h h22 h3 h6 h8 h21 t
  have h29 : ¬ p false 5 6 := fun t => c826 h h22 h10 h12 h6 h8 t
  exact c1112 h h0 h25 h24 h23 h27 h26 h28 h29
theorem c8671 (_x24 : p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 1 4 := fun t => c553 h _x26 _x24 _x29 t _x41 _x42
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c8649 h t _x24 _x39 _x42 _x41 _x26 _x29
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c5792 h h3 _x29 t h9
  have h11 : ¬ p true 1 2 := fun t => c313 h _x26 h9 t _x29 _x39 _x42
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h14 : ¬ p false 2 5 := fun t => c8670 h t _x24 _x39 _x42 _x41 _x26 _x29
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c657 h _x24 h9 h15 _x42 _x41 t
  have h17 : ¬ p true 4 5 := fun t => c653 h _x24 h9 h15 t _x41 _x39
  have h18 : ¬ p true 1 6 := fun t => c337 h _x24 h9 h15 _x42 t _x29
  have h19 : ¬ p false 2 6 := fun t => c8650 h h15 t h12 h9 _x24 h1 _x42 h5 _x41 _x29
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h23 : ¬ p false 4 6 := fun t => c746 h h22 h13 h3 h12 h21 t
  have h24 : ¬ p false 5 6 := fun t => c826 h h22 h7 h1 h3 h12 t
  have h25 : ¬ p false 3 6 := fun t => c758 h h22 h13 h1 h21 h12 t
  exact c2457 h h8 h23 h7 h12 h19 h24 h25 h21 h3 h13 h5 h20 h1
theorem c8672 (_x35 : p true 2 5) (_x30 : ¬ p true 1 4) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 3 5 := fun t => c5792 h h0 _x29 t _x23
  have h2 : ¬ p true 0 1 := fun t => c285 h _x23 t _x29 _x39 _x42 _x35
  have h3 : ¬ p true 3 4 := fun t => c655 h _x25 _x23 _x35 _x42 _x39 t
  exact c1261 h h2 _x28 _x30 _x31 _x24 _x33 h3 h1
theorem c8673 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c8671 h t _x39 _x42 _x41 _x26 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c92 h h1 t h3 _x9 h6 _x17
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c313 h _x26 h8 t _x29 _x39 _x42
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c126 h t h1 _x17 h6 h10 h3
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c589 h _x26 h12 t _x29 _x39 _x42
  have h14 : ¬ p true 2 5 := fun t => c8672 h t h13 h12 h9 h8 h0 _x39 _x42 h4 h5 _x29
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c48 h h1 t _x9 h3 h15 _x17
  exact c8665 h h16 _x16 h15 h10 h7 _x9 _x39 h3 _x41 _x26 _x29
theorem c8675 (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c8335 h _x9 _x17 _x15 t _x12 _x3 _x18 _x16 _x19 _x2 _x14 _x4)
  exact c8330 h h0 _x12 _x13 _x3 _x18 _x16 _x19 _x2 _x14 _x4 _x29
theorem c8676 (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 1 := fun t => c62 h _x4 t _x10 _x17 _x12 _x13
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c8675 h t _x15 _x14 _x2 _x19 _x4 _x9 _x17 _x16 _x3 _x13 _x12 _x29)
  have h2 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 _x14 t h1 _x16
  have h3 : ¬ p false 0 6 := fun t => c650 h t _x2 _x14 _x19 _x16 h1
  have h4 : ¬ p false 4 6 := fun t => c652 h _x3 _x2 _x14 _x19 t h1
  exact c6464 h _x10 _x13 h2 h0 _x16 h4 _x14 _x15 _x19 _x3 _x2 h3
theorem c8677 (_x14 : p false 2 5) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c96 h _x3 _x2 _x13 _x19 _x10 t
  have h1 : ¬ p false 1 2 := fun t => c126 h _x4 _x3 _x17 _x10 t _x13
  have h2 : ¬ p false 0 1 := fun t => c62 h _x4 t _x10 _x17 _x12 _x13
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c8676 h t _x14 _x2 _x19 _x4 _x9 _x17 _x16 _x3 _x13 _x12 _x10 _x29)
  have h4 : ¬ p false 3 6 := fun t => c660 h _x4 _x2 h3 t _x17 _x19
  have h5 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 h3 t _x17 _x16
  have h6 : ¬ p false 0 6 := fun t => c718 h t _x4 _x16 _x17 _x14 h3
  have h7 : ¬ p false 4 6 := fun t => c692 h _x4 _x3 _x17 _x14 h3 t
  exact c1383 h h2 h1 h0 _x9 h6 h4 h7 h5
theorem c8678 (_x17 : p false 3 5) (_x16 : p false 3 4) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c8671 h t _x39 _x42 _x41 _x26 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c8673 h t _x17 _x16 _x39 _x42 _x41 _x26 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c589 h _x26 t h9 _x29 _x39 _x42
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 0 1 := fun t => c62 h h11 t h7 _x17 h5 h3
  have h13 : ¬ p false 1 2 := fun t => c126 h h11 h1 _x17 h7 t h3
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h13 t)
  have h16 : ¬ p true 4 5 := fun t => c511 h _x26 h14 _x29 _x39 _x41 t
  have h17 : ¬ p true 0 2 := fun t => c313 h _x26 t h15 _x29 _x39 _x42
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : ¬ p false 2 5 := fun t => c8677 h t h19 h18 h11 h8 _x17 _x16 h1 h3 h5 h7 _x29
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h22 : ¬ p true 2 6 := fun t => c403 h _x26 h14 h9 _x41 t h21
  have h23 : ¬ p true 0 6 := fun t => c375 h t _x26 h21 h15 _x29 _x39
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h25 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h23)
  exact c724 h h25 h11 h18 _x17 h5 h24
theorem c8679 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h2 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t h4
  have h9 : ¬ p false 5 6 := fun t => c8501 h t _x17 h5 _x4 h4 _x13 h7 _x29
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h11 : ¬ p true 4 5 := fun t => c511 h _x26 h10 _x29 _x39 _x41 t
  have h12 : ¬ p true 1 4 := fun t => c523 h _x26 h10 t _x41 _x39 h2
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : ¬ p false 1 2 := fun t => c80 h _x3 h4 t h7 h13 _x16
  have h16 : ¬ p false 1 6 := fun t => c566 h h5 _x3 _x16 h13 h7 t
  have h17 : ¬ p false 1 3 := fun t => c96 h _x3 h4 _x13 h13 h7 t
  have h18 : ¬ p false 0 5 := fun t => c118 h t _x3 h1 _x13 h14 h7
  exact c1330 h h8 h15 h17 h16 h18 _x14 _x17 h9
theorem c8680 (_x25 : p true 0 4) (_x17 : ¬ p false 3 5) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 3 := fun t => c8671 h t _x39 _x42 _x41 _x26 _x29
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c589 h _x26 _x25 t _x29 _x39 _x42
  have h9 : ¬ p true 1 6 := fun t => c607 h _x26 _x25 _x41 t _x29 h1
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  exact c238 h h0 h3 h7 h5 h10 h11
theorem c8681 (_x16 : p false 3 4) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c8671 h t _x39 _x42 _x41 _x26 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c8678 h t _x16 _x39 _x42 _x41 _x26 _x29
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h9 t
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p true 0 4 := fun t => c8680 h t h8 _x39 _x42 _x41 _x26 _x29
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c4881 h h13 h1 t h11
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c8679 h h13 t h8 _x16 h1 _x39 h3 _x41 _x26 _x29)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h17 : ¬ p false 1 4 := fun t => c120 h h13 h1 h5 h15 h7 t
  have h18 : ¬ p true 1 4 := fun t => c523 h _x26 h16 t _x41 _x39 h9
  exact c9 h h17 h18
theorem c8682 (_x39 : p true 3 6) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 0 3 := fun t => c8671 h t _x39 _x42 _x41 _x26 _x29
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c8681 h t _x39 _x42 _x41 _x26 _x29
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 h9 _x41 _x42
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c66 h h7 h11 h5 t h1 h3
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c2317 h _x26 h9 t _x39 h13 _x41 _x42
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c62 h t h11 h5 h15 h3 h1
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c589 h _x26 h17 t _x29 _x39 _x42
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c92 h h7 t h1 h19 h5 h15
  have h21 : ¬ p false 2 5 := fun t => c48 h h7 h11 h19 h1 t h15
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  exact c655 h h17 h22 h23 _x42 _x39 h9
theorem c8683 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c597 h _x26 _x25 _x37 _x29 t _x42
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 _x37 _x41 _x42
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c166 h t h3 _x9 h7 h9 h5
  have h13 : ¬ p false 2 6 := fun t => c832 h h11 _x9 h7 t h5 _x17
  have h14 : ¬ p false 2 5 := fun t => c830 h h1 _x9 h7 t _x17 h5
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h18 : ¬ p true 1 2 := fun t => c259 h h15 _x25 _x37 _x29 t h16
  have h19 : ¬ p true 0 3 := fun t => c689 h _x26 t _x37 _x41 h16 h17
  have h20 : ¬ p true 3 5 := fun t => c719 h h15 _x25 _x37 t h17 h16
  exact c1249 h h2 h18 h10 h0 h19 h8 h20 h4
theorem c8684 (_x28 : p true 1 2) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c597 h _x26 _x25 _x37 _x29 t _x42
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c858 h h9 h1 t h7 h3 h5
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 _x37 _x41 _x42
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p true 2 5 := fun t => c777 h _x29 _x28 t _x42 _x41 _x37
  have h15 : ¬ p true 2 6 := fun t => c789 h _x29 _x28 t _x42 h11 _x37
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  exact c8472 h _x42 _x25 _x30 h13 h16 h17 _x41 _x26 _x29
theorem c8685 (_x17 : p false 3 5) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c597 h _x26 _x25 _x37 _x29 t _x42
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 _x37 _x41 _x42
  have h3 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c8683 h t _x17 _x37 _x25 _x42 _x41 _x26 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h9 _x41 _x42
  have h11 : ¬ p true 1 2 := fun t => c8684 h t h9 _x37 _x25 _x42 _x41 _x26 _x29
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c1249 h h2 h11 h6 h0 h10 h4 t h3)
  have h13 : ¬ p true 0 2 := fun t => c5792 h h5 _x29 h12 t
  have h14 : ¬ p true 0 6 := fun t => c615 h t _x26 h12 _x29 h9 _x41
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  exact c326 h h16 h15 h5 _x17 h7 h1
theorem c8686 (_x37 : p true 3 4) (_x4 : ¬ p false 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 0 1 := fun t => c505 h _x26 t _x29 _x37 _x41 _x42
  have h8 : ¬ p true 1 6 := fun t => c597 h _x26 h0 _x37 _x29 t _x42
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : ¬ p false 3 5 := fun t => c8685 h t _x37 h0 _x42 _x41 _x26 _x29
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t _x29)
  have h14 : ¬ p true 0 2 := fun t => c5792 h h6 _x29 h12 t
  have h15 : ¬ p true 0 3 := fun t => c8628 h t h12 _x4 h2 h0 _x42 _x41 _x26 _x29
  have h16 : ¬ p false 1 4 := fun t => c166 h h13 h9 t h4 h6 h2
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h19 : ¬ p true 1 2 := fun t => c7932 h t _x29 h16 h11
  have h20 : ¬ p false 1 2 := fun t => c8093 h h9 h18 h10 t h4 h13 h11 h17 h6 h16 h2
  exact c7 h h20 h19
theorem c8687 (_x38 : p true 3 5) (_x4 : ¬ p false 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c8686 h t _x4 _x42 _x41 _x26 _x29
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 0 2 := fun t => c5792 h h8 _x29 _x38 t
  have h10 : ¬ p true 0 1 := fun t => c509 h h2 t _x29 _x38 _x42 _x41
  have h11 : ¬ p true 1 6 := fun t => c607 h _x26 h2 _x41 t _x29 _x38
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  exact c184 h h12 h13 h14 h4 h1 h6
theorem c8688 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h5 : ¬ p false 2 5 := fun t => c60 h h0 h4 h3 t _x13 h2
  have h6 : ¬ p false 0 2 := fun t => c64 h t h4 h3 h1 h2 _x13
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : ¬ p true 1 6 := fun t => c457 h _x25 h8 h7 _x42 t _x30
  have h10 : ¬ p true 1 2 := fun t => c433 h _x26 h8 t _x30 _x41 _x42
  exact c1251 h _x22 h10 _x31 h9 _x24 _x33 _x37 _x38
theorem c8689 (_x11 : p false 1 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c856 h _x11 _x10 _x17 _x16 _x13 t
  have h1 : ¬ p false 2 5 := fun t => c852 h _x11 _x10 t _x13 _x16 _x18
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  exact c403 h _x26 _x22 _x30 _x41 h2 h3
theorem c8690 (_x35 : p true 2 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x37 : ¬ p true 3 4) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c405 h t _x22 _x30 _x41 _x42 _x35
  have h1 : ¬ p true 1 2 := fun t => c487 h _x26 _x25 _x41 _x32 t _x35
  have h2 : ¬ p true 2 6 := fun t => c403 h _x26 _x22 _x30 _x41 t _x35
  exact c1453 h h0 h1 _x34 h2 _x24 _x37 _x38 _x39
theorem c8691 (_x36 : ¬ p true 2 6) (_x35 : ¬ p true 2 5) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1438 h t _x34 _x35 _x36 _x24 _x37 _x38 _x39)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1443 h t _x34 _x35 _x36 _x24 _x37 _x38 _x39)
  exact c433 h _x26 h1 h0 _x30 _x41 _x42
theorem c8692 (_x30 : p true 1 4) (_x4 : ¬ p false 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c8687 h t _x4 _x42 _x41 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c8686 h t _x4 _x42 _x41 _x26 _x29
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 _x30 _x41 _x42
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c8688 h t h12 _x30 h0 h2 h4 h8 _x42 h9 h10 _x41 _x26)
  have h15 : ¬ p false 1 6 := fun t => c8689 h t h14 _x30 h1 h3 h6 h8 h11 _x41 _x26
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c8690 h t h16 h14 h12 _x30 h0 h2 h4 h5 h7 _x42 _x41 _x26
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 0 1 := fun t => c60 h h13 t h11 h18 h8 h3
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c8691 h t h17 h12 _x30 h0 h2 h5 h7 _x42 _x41 _x26)
  have h21 : ¬ p true 1 2 := fun t => c469 h _x26 h4 _x30 t h20 _x42
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h21)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c1458 h t h21 h7 h17 h12 h2 h0 h5)
  have h24 : ¬ p false 0 5 := fun t => c124 h t h13 h3 h8 h22 h11
  have h25 : ¬ p false 4 6 := fun t => c762 h h11 h22 h8 t h6 h1
  have h26 : ¬ p false 5 6 := fun t => c756 h h11 h22 h8 h3 h6 t
  have h27 : ¬ p true 4 5 := fun t => c459 h _x26 h23 h20 h16 _x30 t
  have h28 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h27)
  have h29 : ¬ p false 0 2 := fun t => c80 h h13 t h22 h11 h28 h3
  have h30 : ¬ p false 2 6 := fun t => c778 h h11 h22 t h6 h3 h28
  exact c1124 h h19 h29 _x4 h24 h15 h30 h25 h26
theorem c8693 (_x14 : p false 2 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c92 h _x3 t _x13 _x9 _x10 _x17
  have h1 : ¬ p false 0 5 := fun t => c118 h t _x3 _x12 _x13 _x9 _x10
  have h2 : ¬ p false 2 6 := fun t => c832 h _x10 _x9 _x13 t _x18 _x17
  have h3 : ¬ p false 5 6 := fun t => c828 h _x10 _x9 _x13 _x12 _x18 t
  have h4 : ¬ p false 0 1 := fun t => c48 h _x3 t _x9 _x13 _x14 _x17
  have h5 : ¬ p false 1 6 := fun t => c830 h t _x9 _x13 _x14 _x17 _x18
  have h6 : ¬ p false 4 6 := fun t => c848 h _x10 _x9 t _x18 _x12 _x14
  exact c1124 h h4 h0 _x4 h1 h5 h2 h6 h3
theorem c8694 (_x3 : p false 0 3) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c832 h _x10 _x9 _x13 t _x18 _x17
  have h1 : ¬ p false 5 6 := fun t => c828 h _x10 _x9 _x13 _x12 _x18 t
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p false 0 5 := fun t => c118 h t _x3 _x12 _x13 _x9 _x10
  have h4 : ¬ p false 0 2 := fun t => c92 h _x3 t _x13 _x9 _x10 _x17
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c8693 h t _x3 _x9 _x17 _x4 _x18 _x13 _x12 _x10
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c425 h h5 _x22 _x32 _x41 t h7
  have h9 : ¬ p true 1 2 := fun t => c487 h _x26 h2 _x41 _x32 t h7
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : ¬ p false 0 1 := fun t => c28 h _x3 t h11 _x13 h10 _x17
  have h13 : ¬ p false 1 6 := fun t => c858 h t _x10 h10 _x13 _x12 _x18
  have h14 : ¬ p false 4 6 := fun t => c750 h _x10 h11 _x12 _x18 t h10
  exact c1124 h h12 h4 _x4 h3 h13 h0 h14 h1
theorem c8695 (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x4 : ¬ p false 0 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1134 h t _x2 _x3 _x4 _x11 _x15 _x20 _x21)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c8668 h _x19 _x3 _x4 t _x16 _x14 _x7 _x17 _x2 _x9 _x13 _x12 _x10)
  exact c46 h h1 h0 _x9 _x13 _x12 _x17
theorem c8696 (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x16 : p false 3 4) (_x4 : ¬ p false 0 4) (_x13 : p false 2 4) (_x12 : p false 2 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c8695 h t _x20 _x11 _x14 _x19 _x7 _x3 _x15 _x21 _x9 _x17 _x16 _x4 _x13 _x12 _x10)
  have h1 : ¬ p false 0 1 := fun t => c64 h h0 t _x10 _x17 _x16 _x13
  have h2 : ¬ p false 0 5 := fun t => c86 h t h0 _x12 _x16 _x9 _x10
  exact c8639 h _x21 _x11 _x14 _x15 _x3 _x4 h1 h2 _x9 _x12 _x10
theorem c8697 (_x32 : p true 1 6) (_x22 : p true 0 1) (_x4 : ¬ p false 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c8687 h t _x4 _x42 _x41 _x26 _x29
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c8692 h t _x4 _x42 _x41 _x26 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c832 h h5 h9 h3 t h1 h7
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c828 h h5 h9 h3 h13 h1 t
  have h15 : ¬ p true 3 4 := fun t => c8686 h t _x4 _x42 _x41 _x26 _x29
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c8694 h t _x32 _x22 h9 h7 _x4 h1 h3 h13 h5 _x41 _x26
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c349 h _x26 h18 _x29 t h11 _x42
  have h20 : ¬ p true 4 5 := fun t => c559 h _x26 h18 _x29 _x32 _x41 t
  have h21 : ¬ p true 2 5 := fun t => c353 h _x26 h18 _x29 _x32 h11 t
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h25 : ¬ p false 1 6 := fun t => c770 h t h22 h24 h23 h16 h1
  have h26 : ¬ p false 4 6 := fun t => c762 h h5 h22 h3 t h1 h7
  exact c8696 h h26 h25 h5 h24 h23 h22 h17 h10 h14 h9 h7 h16 _x4 h3 h13
theorem c8698 (_x22 : p true 0 1) (_x4 : ¬ p false 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c8687 h t _x4 _x42 _x41 _x26 _x29
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c8692 h t _x4 _x42 _x41 _x26 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c832 h h5 h9 h3 t h1 h7
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c8686 h t _x4 _x42 _x41 _x26 _x29
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h14 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p true 1 6 := fun t => c8697 h t _x22 _x4 _x42 _x41 _x26 _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1237 h t h8 h4 h16 h14 h12 h6 h0)
  have h19 : ¬ p false 4 5 := fun t => c858 h h17 h5 t h3 h15 h1
  have h20 : ¬ p true 4 5 := fun t => c393 h h13 _x22 h18 h11 _x42 t
  exact c19 h h19 h20
theorem c8699 (_x4 : ¬ p false 0 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : ¬ p true 3 4 := fun t => c8686 h t _x4 _x42 _x41 _x26 _x29
  have h10 : ¬ p true 3 5 := fun t => c8687 h t _x4 _x42 _x41 _x26 _x29
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p true 1 4 := fun t => c8692 h t _x4 _x42 _x41 _x26 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c832 h h7 h13 h3 t h1 h11
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 0 1 := fun t => c8698 h t _x4 _x42 _x41 _x26 _x29
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c1242 h h16 h12 h6 t h4 h9 h10 h0)
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c1257 h h16 t h12 h6 h4 h9 h10 h0)
  have h19 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 h18 h15 _x42
  have h20 : ¬ p true 2 5 := fun t => c487 h _x26 h8 _x41 h17 h18 t
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  exact c8693 h h22 h21 h13 h11 _x4 h1 h3 h5 h7
theorem c8700 (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c8699 h t _x42 _x41 _x26 _x29)
  have h1 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h10 : ¬ p false 3 5 := fun t => c62 h h0 h9 h8 t h6 h4
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h10 t _x29)
  have h13 : ¬ p true 0 2 := fun t => c5792 h h6 _x29 h11 t
  have h14 : ¬ p false 2 5 := fun t => c286 h h12 h9 h8 t h6 h2
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h16 : ¬ p false 0 3 := fun t => c4880 h h14 h0 t h15 h9
  have h17 : ¬ p true 0 3 := fun t => c8647 h h10 _x22 h15 t _x42 _x41 _x26 _x29
  exact c3 h h16 h17
theorem c8701 (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c208 h _x4 _x2 _x12 _x18 t _x9
  have h1 : ¬ p false 1 2 := fun t => c250 h _x6 _x4 _x9 t _x12 _x18
  have h2 : ¬ p false 0 1 := fun t => c166 h _x6 t _x9 _x13 _x12 _x18
  have h3 : ¬ p false 0 5 := fun t => c86 h t _x2 _x12 _x16 _x9 _x10
  have h4 : ¬ p false 1 3 := fun t => c210 h _x6 _x2 _x13 _x9 t _x18
  exact c1330 h h2 h1 h4 h0 h3 _x14 _x17 _x21
theorem c8702 (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c8700 h t _x42 _x41 _x26 _x29)
  have h1 : ¬ p true 3 4 := fun t => c505 h _x26 h0 _x29 t _x41 _x42
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c8699 h t _x42 _x41 _x26 _x29)
  have h4 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h13 : ¬ p false 5 6 := fun t => c8501 h t _x17 h12 h3 _x2 h7 h11 _x29
  have h14 : ¬ p false 1 4 := fun t => c8701 h t h13 h12 _x17 _x14 _x2 h2 h3 h5 h7 h9 h11
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p false 0 3 := fun t => c7856 h _x14 h3 _x41 h2 h9 h5 t _x29 h14 _x17
  have h17 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h15 _x41 _x42
  exact c3 h h16 h17
theorem c8703 (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 _x38 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c8700 h t _x42 _x41 _x26 _x29)
  have h5 : ¬ p true 3 4 := fun t => c505 h _x26 h4 _x29 t _x41 _x42
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c8699 h t _x42 _x41 _x26 _x29)
  have h8 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c8702 h t _x14 h3 _x42 _x41 _x26 _x29)
  have h14 : ¬ p false 1 4 := fun t => c88 h h7 h3 h1 h13 h11 t
  have h15 : ¬ p false 1 2 := fun t => c78 h h7 h3 t h11 h13 h6
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h18 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h16 _x41 _x42
  have h19 : ¬ p true 0 6 := fun t => c615 h t _x26 _x38 _x29 h16 _x41
  have h20 : ¬ p true 2 6 := fun t => c403 h _x26 h4 h16 _x41 t h12
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h24 : ¬ p false 4 5 := fun t => c694 h h22 h21 h13 t h9 h23
  exact c8282 h h21 h3 h23 h24 h17 h12 h7 _x41 _x26 _x29
theorem c8704 (_x17 : p false 3 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c8703 h t _x38 _x42 _x41 _x26 _x29)
  have h1 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 0 2 := fun t => c5792 h h2 _x29 _x38 t
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c8699 h t _x42 _x41 _x26 _x29)
  have h6 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c710 h t h5 h9 h0 _x17 h7
  have h13 : ¬ p false 1 4 := fun t => c88 h h5 h4 h2 _x17 h11 t
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  exact c615 h h14 _x26 _x38 _x29 h15 _x41
theorem c8705 (_x38 : p true 3 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c8700 h t _x42 _x41 _x26 _x29)
  have h1 : ¬ p true 3 4 := fun t => c505 h _x26 h0 _x29 t _x41 _x42
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c8699 h t _x42 _x41 _x26 _x29)
  have h4 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p true 0 2 := fun t => c5792 h h9 _x29 _x38 t
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c8703 h t _x38 _x42 _x41 _x26 _x29)
  have h15 : ¬ p false 0 1 := fun t => c58 h h3 t h11 h14 h9 h2
  have h16 : ¬ p false 1 3 := fun t => c98 h h3 h13 h14 h11 t h2
  have h17 : ¬ p false 1 6 := fun t => c852 h t h11 h14 h7 h2 h5
  have h18 : ¬ p false 5 6 := fun t => c654 h h3 h13 h14 t h5 h2
  have h19 : ¬ p false 3 5 := fun t => c8704 h t _x38 _x42 _x41 _x26 _x29
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h19 t _x29)
  have h21 : ¬ p false 4 5 := fun t => c650 h h20 h13 h14 t h2 h5
  have h22 : ¬ p false 0 5 := fun t => c732 h h20 t h14 h7 h2 h5
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c1318 h h15 h16 t h17 h22 h19 h21 h18)
  have h24 : p false 1 2 := Classical.byContradiction (fun t => c1328 h h15 t h16 h17 h22 h19 h21 h18)
  exact c250 h h20 h3 h23 h24 h9 h5
theorem c8706 (_x2 : p false 0 2) (_x14 : p false 2 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 3 5 := fun t => c8705 h t _x42 _x41 _x26 _x29
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c8699 h t _x42 _x41 _x26 _x29)
  have h7 : ¬ p false 0 6 := fun t => c710 h t h6 h1 _x14 h5 h3
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 0 1 := fun t => c62 h h6 t h12 h5 h10 h1
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c8700 h t _x42 _x41 _x26 _x29)
  have h15 : ¬ p true 3 4 := fun t => c505 h _x26 h14 _x29 t _x41 _x42
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c88 h h6 _x2 h10 h5 h12 t
  have h18 : ¬ p false 1 2 := fun t => c78 h h6 _x2 t h12 h5 h16
  have h19 : ¬ p false 1 3 := fun t => c98 h h6 _x2 _x14 h12 t h16
  have h20 : ¬ p false 5 6 := fun t => c654 h h6 _x2 _x14 t h3 h16
  have h21 : ¬ p false 4 6 := fun t => c648 h h6 _x2 _x14 h5 h3 t
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c1384 h h13 h18 h19 h17 h7 t h21 h20)
  have h25 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h22 _x41 _x42
  have h26 : ¬ p true 0 2 := fun t => c433 h _x26 t h23 h22 _x41 _x42
  have h27 : ¬ p true 2 5 := fun t => c495 h h8 _x26 t h23 h22 _x41
  have h28 : ¬ p false 4 5 := fun t => c660 h h6 _x2 h24 h3 h5 t
  have h29 : ¬ p true 4 5 := fun t => c8040 h h0 t h26 h27 h25 h15 h14 h4 h2 _x41 _x26
  exact c19 h h28 h29
theorem c8707 (_x30 : p true 1 4) (_x23 : p true 0 2) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c8705 h t _x42 _x41 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c8699 h t _x42 _x41 _x26 _x29)
  have h3 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 _x30 _x41 _x42
  have h8 : ¬ p true 1 2 := fun t => c433 h _x26 _x23 t _x30 _x41 _x42
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  exact c126 h h2 h9 h1 h6 h10 h4
theorem c8708 (_x14 : p false 2 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c8699 h t _x42 _x41 _x26 _x29)
  have h5 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c8705 h t _x42 _x41 _x26 _x29
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c62 h h4 t h3 h8 h1 h6
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c8700 h t _x42 _x41 _x26 _x29)
  have h11 : ¬ p true 3 4 := fun t => c505 h _x26 h10 _x29 t _x41 _x42
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c852 h t h3 _x14 h6 h12 h14
  have h16 : ¬ p false 0 2 := fun t => c8706 h t _x14 _x42 _x41 _x26 _x29
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c8707 h t h17 _x42 _x41 _x26 _x29
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c120 h h4 t h1 _x14 h3 h19
  have h21 : ¬ p false 5 6 := fun t => c828 h h3 h19 h6 h1 h14 t
  have h22 : ¬ p false 2 6 := fun t => c832 h h3 h19 h6 t h14 h8
  have h23 : ¬ p false 4 6 := fun t => c848 h h3 h19 t h14 h1 _x14
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c1129 h h9 h16 h20 t h15 h22 h23 h21)
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h27 : ¬ p false 1 2 := fun t => c130 h h25 h4 h19 t h1 h8
  have h28 : ¬ p true 1 2 := fun t => c349 h _x26 h24 _x29 t h26 _x42
  exact c7 h h27 h28
theorem c8709 (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c8705 h t _x42 _x41 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c8699 h t _x42 _x41 _x26 _x29)
  have h5 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 0 6 := fun t => c590 h t h4 h7 h3 h1 h6
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c832 h h3 h7 h11 t h6 h1
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p false 2 5 := fun t => c8708 h t _x42 _x41 _x26 _x29
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c8700 h t _x42 _x41 _x26 _x29)
  have h17 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h18 : ¬ p true 0 3 := fun t => c349 h _x26 t _x29 _x28 h13 _x42
  have h19 : ¬ p true 4 5 := fun t => c387 h h9 h16 _x28 h15 t _x41
  have h20 : ¬ p true 0 4 := fun t => c389 h t h16 _x28 h15 _x42 _x41
  exact c1646 h h18 h17 h0 h5 h20 _x30 h10 h19
theorem c8710 (_x23 : p true 0 2) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c8708 h t _x42 _x41 _x26 _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h2 : ¬ p true 3 5 := fun t => c8705 h t _x42 _x41 _x26 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c8700 h t _x42 _x41 _x26 _x29)
  have h5 : ¬ p true 3 4 := fun t => c505 h _x26 h4 _x29 t _x41 _x42
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c8699 h t _x42 _x41 _x26 _x29)
  have h7 : ¬ p true 3 6 := fun t => c8682 h t _x42 _x41 _x26 _x29
  have h8 : ¬ p true 2 4 := fun t => c8637 h t _x42 _x41 _x26 _x29
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h11 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p true 1 4 := fun t => c8707 h t _x23 _x42 _x41 _x26 _x29
  have h14 : ¬ p true 1 2 := fun t => c8709 h t h13 _x42 _x41 _x26 _x29
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1237 h h14 h13 h11 t h10 h5 h2 h7)
  have h17 : ¬ p false 0 3 := fun t => c126 h h6 t h3 h12 h15 h9
  have h18 : ¬ p true 0 3 := fun t => c337 h t _x23 h1 _x42 h16 _x29
  exact c3 h h17 h18
theorem c8711 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c8699 h t _x42 _x41 _x26 _x29)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c8700 h t _x42 _x41 _x26 _x29)
  have h6 : ¬ p true 3 4 := fun t => c505 h _x26 h5 _x29 t _x41 _x42
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p true 3 5 := fun t => c8705 h t _x42 _x41 _x26 _x29
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 2 5 := fun t => c8708 h t _x42 _x41 _x26 _x29
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c8710 h t _x42 _x41 _x26 _x29
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c88 h h4 h13 h1 h9 h3 t
  have h15 : ¬ p false 1 2 := fun t => c78 h h4 h13 t h3 h9 h7
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h18 : ¬ p true 0 3 := fun t => c553 h _x26 t _x29 h16 _x41 _x42
  have h19 : ¬ p true 2 6 := fun t => c403 h _x26 h5 h16 _x41 t h11
  have h20 : ¬ p true 0 6 := fun t => c495 h t _x26 h11 h17 h16 _x41
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h24 : ¬ p false 4 5 := fun t => c724 h h23 h4 t h9 h1 h22
  exact c8282 h h21 h13 h22 h24 h17 h11 h4 _x41 _x26 _x29
theorem c8712 (_x35 : p true 2 5) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x41 : p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c495 h t _x26 _x35 _x28 _x30 _x41
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c326 h h1 _x2 _x12 _x17 _x10 t
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 0 4 := fun t => c487 h _x26 t _x41 h3 _x28 _x35
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c706 h h1 h5 t _x12 _x17 _x21
  have h7 : ¬ p false 0 1 := fun t => c4881 h h5 _x3 t _x2
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  exact c423 h _x26 h9 h3 _x41 h8 _x35
theorem c8713 (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x4 : p false 0 4) (_x35 : ¬ p true 2 5) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c628 h _x4 _x2 h4 _x17 h2 t
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c326 h _x6 _x2 h4 _x17 h9 t
  have h11 : ¬ p false 1 3 := fun t => c322 h _x6 _x2 h4 t h9 h2
  have h12 : ¬ p false 3 4 := fun t => c714 h _x6 _x4 t h4 h6 h2
  have h13 : ¬ p false 2 4 := fun t => c706 h _x6 _x4 t h4 _x17 h2
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c1277 h _x1 _x7 h11 h10 h13 h12 t h5)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h18 : ¬ p false 3 6 := fun t => c722 h _x6 _x4 h16 h6 h4 t
  have h19 : ¬ p false 2 6 := fun t => c724 h _x6 _x4 h16 _x17 h4 t
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c3835 h h17 t h7 h8 h21 h20 h15 _x30 _x29 h14 _x41 h1 _x35)
  exact c511 h _x26 h0 _x29 h20 _x41 h22
theorem c8714 (_x19 : p false 4 5) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x10 : p false 1 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h1 : ¬ p false 1 3 := fun t => c84 h _x4 _x2 _x12 t _x10 _x19
  have h2 : ¬ p false 3 6 := fun t => c632 h _x4 _x2 _x12 t _x21 _x19
  have h3 : ¬ p false 2 6 := fun t => c680 h _x4 _x3 _x12 t _x21 _x19
  exact c1386 h h0 _x7 h1 _x9 _x6 h3 h2 _x20
theorem c8715 (_x4 : p false 0 4) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x30 : p true 1 4) (_x2 : p false 0 2) (_x7 : ¬ p false 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 2 5 := fun t => c8712 h t _x17 _x3 _x30 _x2 h6 h5 h3 h1 _x41 _x26
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c628 h _x4 _x2 h3 _x17 h5 t
  have h10 : ¬ p false 0 1 := fun t => c4881 h _x4 _x3 t _x2
  have h11 : ¬ p false 1 4 := fun t => c88 h _x4 _x2 h3 _x17 h1 t
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h13 : ¬ p false 0 6 := fun t => c8713 h t h10 _x4 h7 _x17 _x30 _x2 _x7 _x41 _x26 _x29
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p false 4 5 := fun t => c8714 h t h13 h11 h9 _x4 _x3 _x2 _x7 h5 h3 h1
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c499 h h14 _x26 h16 _x30 h6 t
  have h18 : ¬ p true 3 6 := fun t => c511 h _x26 h12 _x29 t _x41 h16
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : ¬ p false 1 6 := fun t => c332 h _x3 _x2 h8 h1 t h20
  have h22 : ¬ p false 2 4 := fun t => c696 h _x4 _x3 _x17 h5 h19 t
  have h23 : ¬ p false 1 3 := fun t => c344 h _x3 _x2 h19 h5 h1 t
  exact c7511 h h9 h21 _x7 h10 h23 h8 _x2 h15 h5 h20 h22
theorem c8716 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c511 h _x26 _x22 _x29 t _x41 _x40
  have h1 : ¬ p true 2 4 := fun t => c501 h _x27 _x26 _x40 t _x28 _x32
  have h2 : ¬ p true 3 4 := fun t => c621 h _x27 _x26 _x40 t _x29 _x32
  exact c8040 h h1 _x40 _x23 _x35 _x24 h2 _x22 _x38 h0 _x41 _x26
theorem c8717 (_x15 : p false 2 6) (_x22 : p true 0 1) (_x6 : ¬ p false 0 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x23 : ¬ p true 0 2) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 1 5 := fun t => c8387 h t _x41 _x29 _x26
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c8591 h t _x41 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c8711 h t _x41 _x26 _x29
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : ¬ p true 2 5 := fun t => c8712 h t h9 h8 _x30 h7 _x28 h6 h4 h2 _x41 _x26
  have h11 : ¬ p false 1 6 := fun t => c340 h h8 h7 _x15 t h2 h9
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c8716 h t h12 _x22 h0 h10 _x38 _x24 _x23 _x28 _x41 _x26 _x29
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c668 h h8 h7 _x15 h6 h14 t
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  exact c6794 h h13 _x23 h1 h14 h15 h16 _x30 _x6 _x29
end A5.SevenCert
