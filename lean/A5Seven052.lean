import A5Seven051
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c11350 (_x21 : p false 5 6) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c612 h h0 h4 _x10 h2 t _x18
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h7 h8
  have h10 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c11347 h t _x21 _x10 _x18 _x2 _x17 _x27 _x29)
  have h14 : ¬ p true 1 6 := fun t => c815 h t _x29 h7 h13 h12 h11
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c11348 h t h15 h13 _x10 _x18 h6 _x2 h10 h11 h2 _x17 h1 h0 h4
  have h17 : ¬ p false 4 6 := fun t => c11349 h t _x21 _x10 _x18 _x2 _x17 _x27 _x29
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c665 h t h8 h11 h18 h13 h7
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 2 5 := fun t => c366 h h4 h20 _x18 h15 h6 t
  have h22 : ¬ p false 0 4 := fun t => c584 h t h20 _x18 _x21 _x10 h2
  exact c1468 h _x2 h9 h21 h10 h22 h5 h16 h17
theorem c11351 (_x19 : p false 4 5) (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : ¬ p false 3 4 := fun t => c612 h _x6 _x5 _x10 _x9 t _x18
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  have h5 : ¬ p false 4 6 := fun t => c11346 h t h4 _x10 _x18 _x7 _x2 _x15 _x9 _x17 _x13 _x6 _x5
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1712 h h4 _x12 h1 _x17 t _x15 h5 _x21)
  have h8 : ¬ p true 0 3 := fun t => c645 h t h2 _x34 h6 h0 h3
  have h9 : ¬ p false 0 3 := fun t => c580 h _x4 t _x18 h7 _x10 _x19
  exact c3 h h9 h8
theorem c11352 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 h2
  have h4 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h6 _x29 t _x17)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c612 h h9 h11 _x10 h7 t _x18
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 5 6 := fun t => c11350 h t _x10 _x18 _x2 _x17 _x27 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c817 h t _x29 h1 h15 h5 h8
  have h17 : ¬ p true 1 5 := fun t => c805 h t _x29 h13 h8 h5 h15
  have h18 : ¬ p true 0 4 := fun t => c667 h t h2 h5 h15 h1 h13
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 4 5 := fun t => c11351 h t h19 h14 _x10 _x18 h0 h3 _x2 h4 h7 _x17 h6 h8 h9 h11
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c815 h t _x29 h1 h21 h8 h5
  have h23 : ¬ p true 1 2 := fun t => c789 h _x29 t h5 h15 h21 h13
  have h24 : ¬ p true 0 3 := fun t => c669 h t h2 h5 h15 h21 h13
  exact c888 h h24 h18 h10 _x27 h23 h16 h17 h22
theorem c11353 (_x1 : ¬ p false 0 1) (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11352 h t _x18 _x2 _x17 _x27 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c11340 h _x1 t _x40 _x18 h0 _x2 _x17 _x27 _x29)
  exact c293 h h2 h5 h1 h4 h6 h3
theorem c11354 (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11353 h t _x40 _x18 _x2 _x17 _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 1 3 := fun t => c618 h h1 h5 h6 h3 t _x18
  have h8 : ¬ p false 1 5 := fun t => c11352 h t _x18 _x2 _x17 _x27 _x29
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h16 : ¬ p false 3 4 := fun t => c516 h h5 h0 h3 t _x18 _x21
  have h17 : ¬ p false 0 3 := fun t => c520 h t h0 h3 h6 _x21 _x18
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c1421 h _x2 h2 t h12 h17 h7 h16 _x17)
  have h21 : ¬ p true 5 6 := fun t => c805 h h9 _x29 h18 h15 h13 t
  have h22 : ¬ p true 1 6 := fun t => c857 h t h9 h14 h18 h15 h13
  have h23 : ¬ p true 0 1 := fun t => c65 h h11 t h9 h14 h18 h15
  have h24 : ¬ p true 1 4 := fun t => c93 h h19 h11 h15 t h9 h14
  have h25 : ¬ p false 4 6 := fun t => c386 h h1 h0 h10 h20 h6 t
  have h26 : p true 4 6 := Classical.byContradiction (fun t => c20 h h25 t)
  have h27 : ¬ p true 2 5 := fun t => c809 h h9 _x29 h18 h26 h13 t
  have h28 : ¬ p true 1 2 := fun t => c783 h h9 t h13 h26 h18 h14
  exact c1349 h h23 h28 h24 h22 h4 h27 _x40 h21
theorem c11355 (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11352 h t _x18 _x2 _x17 _x27 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 h3
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : ¬ p false 5 6 := fun t => c11354 h t _x40 _x18 _x2 _x17 _x27 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c817 h t _x29 h2 h10 h6 h7
  have h12 : ¬ p true 0 1 := fun t => c281 h h3 t _x29 h2 h10 h6
  have h13 : ¬ p true 3 4 := fun t => c805 h h1 _x29 t h7 h6 h10
  have h14 : ¬ p true 0 3 := fun t => c345 h t h3 h6 h10 h1 _x29
  have h15 : ¬ p true 4 6 := fun t => c793 h h1 _x29 h5 h7 t h10
  exact c1043 h h12 h14 h8 _x27 h11 h13 _x40 h15
theorem c11356 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 h1
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h6 _x29 t _x17)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c11352 h t _x18 _x2 _x17 _x27 _x29
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c11355 h t _x18 _x2 _x17 _x27 _x29)
  have h14 : ¬ p true 1 6 := fun t => c815 h t _x29 h0 h13 h8 h5
  have h15 : ¬ p true 0 1 := fun t => c45 h h1 t _x29 h0 h13 h8
  have h16 : ¬ p true 3 6 := fun t => c819 h h12 _x29 t h5 h8 h13
  have h17 : ¬ p true 0 3 := fun t => c97 h t h1 h8 h13 h12 _x29
  have h18 : ¬ p true 0 4 := fun t => c85 h t h1 h3 _x29 h12 h13
  have h19 : ¬ p true 4 6 := fun t => c799 h h12 _x29 h3 h5 t h13
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c1143 h h15 h17 h18 h9 h14 h16 h19 t)
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h26 : ¬ p false 4 5 := fun t => c578 h h10 h22 _x18 h20 h7 t
  have h27 : ¬ p false 3 4 := fun t => c9710 h t h4 h23 h20 h6 h22 h21 h26 h7 h2 _x2 _x17 _x18 h25
  have h28 : ¬ p true 3 4 := fun t => c805 h h12 _x29 t h8 h5 h24
  exact c16 h h27 h28
theorem c11357 (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x16 : p false 3 4) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c494 h _x6 _x5 t _x7 _x9 _x20
  have h1 : ¬ p false 1 3 := fun t => c610 h _x6 _x5 _x10 t _x16 _x20
  exact c1419 h _x2 _x13 h0 _x15 _x3 h1 _x17 _x18
theorem c11358 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 3 6 := fun t => c11356 h t _x2 _x17 _x27 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h7 _x29 t _x17)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c562 h h11 t _x16 h8 _x10 _x21
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c11357 h t h14 _x16 _x10 h1 h3 _x2 h5 h8 _x17 h7 h11 h13
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c165 h h4 t _x29 h2 h17 h10
  have h19 : ¬ p true 5 6 := fun t => c645 h h15 h4 h10 h17 t h9
  have h20 : ¬ p true 1 4 := fun t => c225 h h15 h4 h6 h17 t _x29
  have h21 : ¬ p true 1 6 := fun t => c217 h h15 h4 h10 h17 t _x29
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h23 : ¬ p false 1 3 := fun t => c502 h h11 h22 t _x16 h0 _x21
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c1419 h _x2 h7 t h5 h14 h23 _x17 h1)
  have h25 : ¬ p false 0 4 := fun t => c466 h h11 t h8 h3 h24 _x21
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  have h27 : ¬ p true 1 2 := fun t => c193 h h26 h4 t _x29 h2 h17
  have h28 : ¬ p true 2 5 := fun t => c693 h h26 h15 h9 t h6 h17
  exact c1349 h h18 h27 h20 h21 h12 h28 _x40 h19
theorem c11359 (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c494 h _x6 _x5 t _x7 _x9 _x20
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c1418 h _x2 _x13 h0 _x15 t _x16 _x17 _x18)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1417 h _x2 _x13 h0 _x15 t _x16 _x17 _x18)
  exact c554 h _x6 h1 h2 _x10 _x19 _x20
theorem c11360 (_x3 : ¬ p false 0 3) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 3 6 := fun t => c11356 h t _x2 _x17 _x27 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c165 h h1 t _x29 h3 _x41 h0
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h6 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h8 _x29 t _x17)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c1418 h _x2 h8 t h6 _x3 _x16 _x17 h2)
  have h15 : ¬ p true 5 6 := fun t => c645 h h13 h1 h0 _x41 t h10
  have h16 : ¬ p true 1 4 := fun t => c225 h h13 h1 h7 _x41 t _x29
  have h17 : ¬ p true 1 6 := fun t => c217 h h13 h1 h0 _x41 t _x29
  have h18 : ¬ p false 0 4 := fun t => c466 h h11 t h9 h5 h14 _x21
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c193 h h19 h1 t _x29 h3 _x41
  have h21 : ¬ p true 2 5 := fun t => c693 h h19 h13 h10 t h7 _x41
  exact c1349 h h4 h20 h16 h17 h12 h21 _x40 h15
theorem c11361 (_x21 : p false 5 6) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 3 6 := fun t => c11356 h t _x2 _x17 _x27 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 h5
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h10 _x29 t _x17)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c11358 h t _x21 _x10 _x40 _x2 _x17 _x27 _x29
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p false 4 6 := fun t => c11359 h t h16 _x10 h0 h1 h3 _x2 h8 h11 _x17 h10 h13 h15
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 0 1 := fun t => c165 h h5 t _x29 h2 h19 h12
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c11360 h t h19 h16 _x21 _x40 _x2 _x17 _x27 _x29)
  have h22 : ¬ p false 1 3 := fun t => c550 h h13 h21 t h11 h0 _x21
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c1417 h _x2 h10 t h8 h22 h16 _x17 h1)
  have h24 : ¬ p false 0 4 := fun t => c466 h h13 t h11 h3 h23 _x21
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h26 : ¬ p true 1 6 := fun t => c205 h h25 h5 h7 _x29 t h19
  have h27 : ¬ p true 5 6 := fun t => c667 h h25 h5 h9 t h4 h17
  have h28 : ¬ p true 1 4 := fun t => c223 h h25 h5 h9 h2 _x29 t
  have h29 : ¬ p true 1 2 := fun t => c193 h h25 h5 t _x29 h2 h19
  have h30 : ¬ p true 2 5 := fun t => c649 h h25 h5 t h4 h2 h19
  exact c1349 h h20 h29 h28 h26 h14 h30 _x40 h27
theorem c11362 (_x20 : p false 4 6) (_x16 : p false 3 4) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 5 6 := fun t => c11361 h t _x10 _x40 _x2 _x17 _x27 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c281 h h1 t _x29 h2 h4 h0
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 1 4 := fun t => c817 h t _x29 h2 h4 h0 h6
  have h8 : ¬ p false 3 6 := fun t => c11356 h t _x2 _x17 _x27 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h10 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h11 _x29 t _x17)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c494 h h13 h15 t h9 h12 _x20
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c11357 h _x20 t _x16 _x10 h8 h9 _x2 h10 h12 _x17 h11 h13 h15)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : ¬ p false 1 6 := fun t => c568 h h15 h17 _x16 _x20 t _x10
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c803 h h20 _x29 t h6 h18 h4
  have h22 : ¬ p true 0 3 := fun t => c337 h t h1 h18 h4 h20 _x29
  have h23 : ¬ p true 4 6 := fun t => c811 h h20 _x29 h2 h18 h6 t
  exact c1043 h h5 h22 h14 _x27 h7 h21 _x40 h23
theorem c11363 (_x16 : p false 3 4) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 5 6 := fun t => c11361 h t _x10 _x40 _x2 _x17 _x27 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c817 h t _x29 h2 h4 h0 h1
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 h7
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h10 _x29 t _x17)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c11362 h t _x16 _x10 _x40 _x2 _x17 _x27 _x29
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c793 h t _x29 h9 h1 h15 h4
  have h17 : ¬ p true 0 4 := fun t => c629 h t h7 h9 h2 h4 h15
  have h18 : ¬ p true 0 3 := fun t => c645 h t h7 h1 h15 h4 h2
  have h19 : ¬ p true 1 2 := fun t => c765 h _x29 t h1 h15 h4 h2
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c888 h h18 h17 h12 _x27 h19 h5 h16 t)
  have h22 : ¬ p false 2 5 := fun t => c122 h h13 h20 _x16 h11 h6 t
  have h23 : ¬ p true 2 5 := fun t => c811 h h21 _x29 h2 t h1 h15
  exact c14 h h22 h23
theorem c11364 (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 3 6 := fun t => c11356 h t _x2 _x17 _x27 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 h5
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h10 _x29 t _x17)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c11361 h t _x10 _x40 _x2 _x17 _x27 _x29
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p false 3 4 := fun t => c11363 h t _x10 _x40 _x2 _x17 _x27 _x29
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p false 4 6 := fun t => c11359 h t h18 _x10 h0 h1 h3 _x2 h8 h11 _x17 h10 h13 h15
  have h21 : ¬ p true 0 4 := fun t => c667 h t h5 h9 h17 h4 h19
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  have h24 : ¬ p true 0 3 := fun t => c645 h t h5 h12 h22 h17 h4
  have h25 : ¬ p true 2 5 := fun t => c2988 h h17 h12 h7 h22 h9 h2 h4 h19 t
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h24)
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h25)
  have h28 : ¬ p false 1 6 := fun t => c484 h h13 h23 h0 h27 h3 t
  have h29 : ¬ p false 1 3 := fun t => c108 h h23 h26 t h3 h27 h0
  exact c1712 h h29 h6 h18 _x17 h28 h8 h20 h16
theorem c11365 (_x14 : ¬ p false 2 5) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h3 : ¬ p false 3 6 := fun t => c11356 h t _x2 _x17 _x27 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 1 5 := fun t => c11364 h t _x40 _x2 _x17 _x27 _x29
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c293 h h1 t h7 h5 h4 h2
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 1 3 := fun t => c502 h h10 h9 t _x16 h0 _x21
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p true 1 4 := fun t => c833 h h7 t h12 h2 h4 h5
  have h14 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h15 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h15 _x29 t _x17)
  have h17 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1419 h _x2 h15 _x14 h14 t h11 _x17 h3)
  have h21 : ¬ p true 4 6 := fun t => c823 h h7 _x29 h4 t h12 h19
  have h22 : ¬ p false 1 6 := fun t => c564 h h18 h20 _x16 h16 t _x21
  have h23 : ¬ p true 1 6 := fun t => c11233 h h7 h13 h8 _x40 h21 t h4 h1 h19 h12 _x27 h17
  exact c11 h h22 h23
theorem c11366 (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 5 6 := fun t => c793 h _x31 _x29 _x33 _x34 _x41 t
  have h2 : ¬ p true 2 5 := fun t => c823 h _x31 _x29 _x39 _x41 _x34 t
  have h3 : ¬ p true 1 6 := fun t => c855 h t _x31 _x38 _x33 _x34 _x41
  have h4 : ¬ p true 1 2 := fun t => c763 h _x31 t _x34 _x41 _x39 _x38
  exact c1349 h _x22 h4 _x30 h3 h0 h2 _x40 h1
theorem c11367 (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 0 3 := fun t => c345 h t _x23 _x36 _x42 _x31 _x29
  have h3 : ¬ p true 3 4 := fun t => c805 h _x31 _x29 t h0 _x36 _x42
  exact c1043 h _x22 h2 h1 _x27 _x30 h3 _x40 _x41
theorem c11368 (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c11356 h t _x2 _x17 _x27 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 h4
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h9 _x29 t _x17)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h16 : ¬ p false 1 5 := fun t => c11364 h t _x40 _x2 _x17 _x27 _x29
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c833 h h17 t h11 h8 h1 h3
  have h19 : ¬ p true 0 1 := fun t => c293 h h4 t h17 h3 h1 h8
  have h20 : ¬ p true 4 6 := fun t => c11366 h t h19 h18 h17 _x40 h1 h6 h3 h11 _x29
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h22 : ¬ p false 2 5 := fun t => c494 h h12 h14 t h2 h10 h21
  have h23 : ¬ p true 5 6 := fun t => c11367 h t h20 h19 h18 h17 _x40 h4 h8 _x27 _x29
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h25 : ¬ p false 3 4 := fun t => c11365 h h22 h24 t _x40 _x2 _x17 _x27 _x29
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c1418 h _x2 h9 h22 h7 t h25 _x17 h0)
  have h27 : p false 1 3 := Classical.byContradiction (fun t => c1417 h _x2 h9 h22 h7 t h25 _x17 h0)
  exact c550 h h12 h26 h27 h10 h15 h24
theorem c11369 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x4 : p false 0 4) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c562 h _x6 t _x16 _x9 _x10 _x21
  have h1 : ¬ p false 2 5 := fun t => c466 h _x6 _x4 _x9 _x7 t _x21
  have h2 : ¬ p false 1 3 := fun t => c596 h _x5 _x4 _x16 t _x11 _x21
  exact c1419 h _x2 _x13 h1 _x15 h0 h2 _x17 _x18
theorem c11370 (_x42 : p true 5 6) (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c11356 h t _x2 _x17 _x27 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11368 h t _x2 _x17 _x27 _x29)
  have h6 : ¬ p true 0 4 := fun t => c661 h t h4 h2 h1 h3 h5
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p true 1 5 := fun t => c819 h t _x29 h1 h2 h7 h5
  have h9 : ¬ p true 1 6 := fun t => c815 h t _x29 h3 h5 h7 h2
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : ¬ p true 1 4 := fun t => c817 h t _x29 h3 _x42 h2 h7
  have h12 : ¬ p true 0 3 := fun t => c641 h t h4 h7 h5 _x42 h1
  have h13 : ¬ p true 1 2 := fun t => c761 h _x29 t h7 h5 _x42 h1
  exact c888 h h12 h6 h10 _x27 h13 h11 h8 h9
theorem c11371 (_x2 : ¬ p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c11345 h t _x2 _x17 _x27 _x29)
  have h11 : ¬ p false 3 6 := fun t => c11356 h t _x2 _x17 _x27 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c11368 h t _x2 _x17 _x27 _x29)
  have h14 : ¬ p true 1 6 := fun t => c815 h t _x29 h4 h13 h5 h1
  have h15 : ¬ p true 1 5 := fun t => c819 h t _x29 h12 h1 h5 h13
  have h16 : ¬ p true 0 4 := fun t => c661 h t h9 h1 h12 h4 h13
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h20 : ¬ p true 5 6 := fun t => c11370 h t _x2 _x17 _x27 _x29
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h22 : ¬ p false 2 5 := fun t => c466 h h6 h19 h3 h10 t h21
  have h23 : ¬ p false 3 4 := fun t => c11369 h h21 t h19 h18 h17 h11 h10 _x2 h0 h3 _x17 h2 h6 h8
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c1418 h _x2 h2 h22 h0 t h23 _x17 h11)
  have h26 : p false 1 3 := Classical.byContradiction (fun t => c1417 h _x2 h2 h22 h0 t h23 _x17 h11)
  have h27 : ¬ p true 1 4 := fun t => c821 h t _x29 h12 h1 h24 h13
  have h28 : ¬ p false 4 6 := fun t => c552 h h8 h25 h26 h3 t h21
  have h29 : p true 4 6 := Classical.byContradiction (fun t => c20 h h28 t)
  have h30 : ¬ p true 1 2 := fun t => c785 h _x29 t h1 h29 h13 h4
  have h31 : ¬ p true 0 3 := fun t => c665 h t h9 h1 h29 h13 h4
  exact c888 h h31 h16 h7 _x27 h30 h27 h15 h14
theorem c11372 (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x8 : ¬ p false 1 3) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c612 h _x6 _x5 _x10 _x9 t _x18
  have h1 : ¬ p false 0 3 := fun t => c582 h _x5 t _x18 _x20 _x9 _x10
  have h2 : ¬ p false 2 5 := fun t => c450 h _x6 _x2 t _x10 _x9 _x20
  exact c1416 h _x7 _x13 h2 _x15 h1 _x8 h0 _x17
theorem c11373 (_x23 : p true 0 2) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 5 6 := fun t => c765 h _x29 h2 h1 _x41 t h0
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h7 _x29 t _x17)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c618 h h6 h10 _x19 h8 t _x18
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h13 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h15 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 h5 _x41 h14
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c520 h t h16 h8 _x19 h4 _x18
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c1416 h _x7 h7 t h13 h17 h11 _x16 _x17)
  have h20 : ¬ p true 1 6 := fun t => c217 h h18 _x23 h1 _x41 t _x29
  have h21 : ¬ p false 1 6 := fun t => c454 h h6 h12 h19 _x19 h8 t
  exact c11 h h21 h20
theorem c11374 (_x3 : ¬ p false 0 3) (_x23 : ¬ p true 0 2) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 1 5 := fun t => c783 h t h3 h0 _x41 h1 h2
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 5 6 := fun t => c765 h _x29 h3 h5 _x41 t h2
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h9 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h10 _x29 t _x17)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c1416 h _x7 h10 t h9 _x3 _x8 _x16 _x17)
  have h15 : ¬ p true 0 4 := fun t => c229 h t h13 _x29 h3 h0 _x41
  have h16 : ¬ p true 0 1 := fun t => c153 h h13 t h3 h0 _x41 h1
  have h17 : ¬ p false 1 6 := fun t => c454 h h12 h8 h14 h7 h11 t
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c1099 h h16 _x23 h15 _x27 h4 t _x40 h6)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  exact c767 h h19 h3 h18 h2 h1 _x41
theorem c11375 (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c612 h h0 h4 _x10 h2 t _x18
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 1 3 := fun t => c618 h h0 h4 h6 h2 t _x18
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h9 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 4 6 := fun t => c11372 h t _x7 _x10 h7 _x18 h8 h9 h2 _x17 h1 h0 h4
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c765 h _x29 h12 h11 h14 t h10
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p true 0 2 := fun t => c11373 h t h14 _x7 h5 h6 _x18 _x17 _x27 _x29
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c11374 h t h17 h14 _x7 h5 h7 _x40 _x17 _x27 _x29)
  have h19 : ¬ p false 1 6 := fun t => c578 h h4 h18 _x18 t h2 h6
  have h20 : ¬ p false 0 4 := fun t => c584 h t h18 _x18 h16 _x10 h2
  have h21 : ¬ p false 0 1 := fun t => c520 h h18 t h2 h6 h16 _x18
  exact c6777 h _x18 h21 h7 h13 h19 h18 h16 h20 h8 _x10 h6 h5
theorem c11376 (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h1 _x29 t _x17)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 1 3 := fun t => c618 h h0 h4 h5 h2 t _x18
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h8 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p false 3 4 := fun t => c612 h h0 h4 _x10 h2 t _x18
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c11375 h t _x10 _x40 _x18 _x17 _x27 _x29)
  have h15 : ¬ p false 5 6 := fun t => c430 h h0 h7 h14 h2 h5 t
  have h16 : ¬ p false 2 3 := fun t => c370 h h0 h4 _x10 h14 t _x18
  have h17 : ¬ p false 4 6 := fun t => c434 h h0 h7 h14 _x10 h5 t
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1712 h h6 h16 h12 _x17 t h8 h17 h15)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h22 : ¬ p true 1 4 := fun t => c817 h t _x29 h10 h18 h9 h11
  have h23 : ¬ p true 1 5 := fun t => c805 h t _x29 h13 h11 h9 h18
  have h24 : ¬ p false 2 5 := fun t => c454 h h0 h7 t h5 h2 h19
  have h25 : ¬ p false 0 3 := fun t => c578 h h4 t _x18 h19 h2 h5
  have h26 : ¬ p true 1 2 := fun t => c765 h _x29 t h11 h21 h18 h10
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  have h28 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  have h29 : ¬ p true 1 6 := fun t => c803 h t _x29 h13 h11 h27 h18
  have h30 : ¬ p true 0 4 := fun t => c677 h t h28 h20 h27 h18 h21
  have h31 : ¬ p true 0 2 := fun t => c645 h h28 t h11 h21 h18 h10
  exact c893 h h31 h30 h3 _x27 h26 h22 h23 h29
theorem c11377 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x14 : ¬ p false 2 5) (_x28 : p true 1 2) (_x10 : ¬ p false 1 5) (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 3 := fun t => c618 h h3 _x5 h4 _x9 t _x18
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1172 h _x1 h5 _x10 t _x12 _x13 _x14 _x15)
  have h8 : ¬ p true 0 4 := fun t => c63 h t h6 h2 _x38 h0 _x34
  have h9 : ¬ p true 3 6 := fun t => c293 h _x23 h6 h2 _x38 t _x36
  have h10 : ¬ p false 0 3 := fun t => c578 h _x5 t _x18 h7 _x9 h4
  have h11 : ¬ p true 0 3 := fun t => c10955 h t h8 h1 h2 _x40 h9 _x38 h6 _x36 _x28 _x34 _x27
  exact c3 h h10 h11
theorem c11378 (_x23 : p true 0 2) (_x16 : p false 3 4) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 2 5 := fun t => c650 h h0 h1 t h2 _x16 _x18
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c11376 h t _x40 _x18 _x17 _x27 _x29
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h9 _x29 t _x17)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c5792 h t _x29 h11 _x23
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c11377 h t h15 _x23 h3 _x28 h5 _x40 _x18 h7 h8 h10 h11 h9 h12 _x27 h14)
  have h18 : ¬ p false 5 6 := fun t => c516 h h14 h17 h10 _x16 _x18 t
  have h19 : ¬ p false 1 6 := fun t => c538 h h14 h17 t _x18 _x16 h2
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : ¬ p true 1 4 := fun t => c817 h t _x29 h11 h20 h8 h12
  have h23 : ¬ p true 3 4 := fun t => c805 h h6 _x29 t h12 h8 h20
  have h24 : ¬ p true 4 6 := fun t => c793 h h6 _x29 h16 h12 t h20
  have h25 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 h11 h20 h8
  exact c3131 h h25 h22 _x29 h20 h16 h23 h21 h6 _x40 h8 h24 h4
theorem c11379 (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x34 : p true 2 4) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10955 h _x24 _x25 _x35 _x31 _x40 t _x38 _x22 _x36 _x28 _x34 _x27)
  exact c289 h _x24 _x22 _x31 _x35 _x36 h0
theorem c11380 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x28 : p true 1 2) (_x10 : ¬ p false 1 5) (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x36 : p true 2 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 2 5 := fun t => c650 h h0 _x2 t h1 _x16 _x18
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 1 3 := fun t => c618 h h0 _x5 h1 _x9 t _x18
  have h6 : ¬ p false 0 1 := fun t => c516 h _x5 t _x9 _x16 _x18 _x21
  have h7 : ¬ p false 2 3 := fun t => c622 h h0 _x2 t _x16 h1 _x21
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c1172 h h6 h5 _x10 t h7 _x13 h2 _x15)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : ¬ p true 0 4 := fun t => c63 h t h8 h4 _x38 h10 _x34
  have h12 : ¬ p false 0 3 := fun t => c578 h _x5 t _x18 h9 _x9 h1
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  exact c11379 h h13 h11 h4 h3 _x40 _x27 _x38 h8 _x36 _x28 _x34
theorem c11381 (_x16 : p false 3 4) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11376 h t _x40 _x18 _x17 _x27 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h3 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h5 _x29 t _x17)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p true 0 2 := fun t => c11378 h t _x16 _x28 _x40 _x18 _x17 _x27 _x29
  have h12 : ¬ p false 5 6 := fun t => c11380 h t _x16 _x28 h0 _x40 _x18 h2 h3 h4 h6 h7 h5 h8 _x27 h10
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c817 h t _x29 h7 h13 h4 h8
  have h15 : ¬ p true 3 4 := fun t => c805 h h1 _x29 t h8 h4 h13
  have h16 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h8 t h13 h7
  exact c11077 h h15 _x40 h14 h16 h13 h11 h7 h4 _x28 _x27 h9
theorem c11382 (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11376 h t _x40 _x18 _x17 _x27 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 1 3 := fun t => c618 h h2 h6 h7 h4 t _x18
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h10 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p false 3 4 := fun t => c11381 h t h14 _x40 _x18 _x17 _x27 _x29
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c857 h t h1 h12 h16 h13 h11
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c454 h h2 h9 t h7 h4 h18
  have h20 : ¬ p false 0 3 := fun t => c578 h h6 t _x18 h18 h4 h7
  exact c1416 h _x7 h3 h19 h10 h20 h8 h15 _x17
theorem c11383 (_x40 : ¬ p true 4 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 1 5 := fun t => c11376 h t _x40 _x18 _x17 _x27 _x29
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c11382 h t _x40 _x18 _x17 _x27 _x29)
  have h10 : ¬ p false 3 4 := fun t => c194 h h5 h0 h9 h3 t _x18
  have h11 : ¬ p false 5 6 := fun t => c430 h h5 h0 h9 h3 h6 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  exact c805 h h8 _x29 h12 h4 h1 h13
theorem c11384 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x28 : p true 1 2) (_x11 : p false 1 6) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c516 h _x5 t _x9 _x16 _x18 _x21
  have h1 : ¬ p false 0 3 := fun t => c564 h _x5 t _x16 _x9 _x11 _x21
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  exact c29 h h3 h2 _x28 _x34 _x40 _x38
theorem c11385 (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x11 : p false 1 6) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 1 5 := fun t => c612 h _x6 _x5 t _x9 _x16 _x18
  have h3 : ¬ p false 2 3 := fun t => c206 h _x6 _x2 t _x16 _x9 _x11
  have h4 : ¬ p false 5 6 := fun t => c11384 h t _x16 h0 _x11 _x40 _x18 _x9 h1 _x34 _x5
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c1512 h _x7 h3 _x13 _x15 h2 _x17 t h4)
  have h6 : ¬ p false 0 3 := fun t => c578 h _x5 t _x18 _x11 _x9 h5
  have h7 : ¬ p false 0 1 := fun t => c538 h _x5 t _x11 _x18 _x16 h5
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  exact c29 h h8 h9 h0 _x34 _x40 h1
theorem c11386 (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11383 h t _x18 _x17 _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h7 _x29 t _x17)
  have h9 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 1 6 := fun t => c815 h t _x29 h11 h2 h6 h1
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c11385 h t _x7 h13 h2 _x18 h10 h9 h8 _x17 h7 h6 h5 h4
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c789 h _x29 h0 h1 t h2 h15
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p true 4 6 := fun t => c785 h _x29 h0 h1 t h2 h11
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c11372 h h19 _x7 _x10 t _x18 h10 h9 h8 _x17 h7 h5 h4)
  have h21 : ¬ p false 0 3 := fun t => c582 h h4 t _x18 h19 h8 _x10
  have h22 : ¬ p false 2 5 := fun t => c450 h h5 h10 t _x10 h8 h19
  have h23 : ¬ p false 0 4 := fun t => c588 h h4 t h8 h20 _x18 h17
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h23 t)
  exact c109 h h26 h24 _x29 h0 h25 h2
theorem c11387 (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c29 h _x24 t _x28 _x34 _x40 _x38
  have h1 : ¬ p true 0 4 := fun t => c127 h t _x24 _x38 _x31 _x28 _x34
  exact c1148 h h0 _x23 h1 _x26 _x32 _x39 _x41 _x42
theorem c11388 (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11383 h t _x18 _x17 _x27 _x29)
  have h4 : ¬ p true 1 6 := fun t => c815 h t _x29 h0 h3 h2 h1
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h7 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h8 _x29 t _x17)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p true 4 6 := fun t => c785 h _x29 h13 h1 t h3 h0
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c11385 h t _x7 h5 h3 _x18 h6 h7 h9 _x17 h8 h2 h10 h12
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c789 h _x29 h13 h1 t h3 h17
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c11386 h t _x7 _x18 _x17 _x27 _x29
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : ¬ p true 0 2 := fun t => c11310 h t h21 h3 h6 h13 h0 h2 _x29
  have h23 : ¬ p true 3 6 := fun t => c819 h h21 _x29 t h1 h2 h3
  have h24 : ¬ p true 0 3 := fun t => c11387 h t h23 h22 h21 h18 h14 h13 h4 h3 h0 h2 h11
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h24)
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c7476 h h23 h4 h22 h24 t h11 h3 h18 h13 _x29 h0)
  have h27 : p true 0 1 := Classical.byContradiction (fun t => c1153 h t h22 h24 h11 h4 h23 h14 h18)
  have h28 : ¬ p false 4 5 := fun t => c578 h h12 h25 _x18 h5 h9 t
  have h29 : ¬ p true 2 3 := fun t => c63 h h26 h27 h21 h0 t h2
  have h30 : ¬ p true 2 5 := fun t => c43 h h26 h27 _x29 h0 t h2
  have h31 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h29)
  have h32 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h30)
  exact c7505 h h15 h31 h25 h20 h12 h32 h6 h28 h19 _x18 h8 h10
theorem c11389 (_x21 : p false 5 6) (_x10 : p false 1 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11383 h t _x18 _x17 _x27 _x29)
  have h4 : ¬ p true 1 6 := fun t => c815 h t _x29 h0 h3 h2 h1
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h9 : ¬ p false 2 3 := fun t => c328 h h7 h8 t _x18 h5 _x10
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c11388 h t _x18 _x17 _x27 _x29)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h12 _x29 t _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p false 4 5 := fun t => c430 h h14 h8 h11 h13 t _x21
  have h16 : ¬ p false 4 6 := fun t => c432 h h7 h8 h11 h13 t _x21
  have h17 : ¬ p false 1 3 := fun t => c312 h h7 h8 h11 t _x18 _x21
  have h18 : ¬ p false 0 3 := fun t => c316 h t h8 h11 _x10 _x21 _x18
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c2158 h h17 h9 h12 h11 h16 h15 _x10 h18 t h14 h8)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h22 : ¬ p false 2 5 := fun t => c456 h h19 h8 t _x21 h5 h13
  have h23 : ¬ p true 1 2 := fun t => c785 h _x29 t h1 h20 h3 h0
  have h24 : ¬ p true 1 5 := fun t => c799 h t _x29 h10 h1 h20 h3
  have h25 : ¬ p true 0 2 := fun t => c665 h h21 t h1 h20 h3 h0
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h27 : ¬ p true 1 4 := fun t => c813 h t _x29 h0 h26 h1 h20
  have h28 : ¬ p true 0 4 := fun t => c693 h t h21 h0 h26 h1 h20
  exact c893 h h25 h28 h6 _x27 h23 h27 h24 h4
theorem c11390 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h0 _x29 t _x17)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c11388 h t _x18 _x17 _x27 _x29)
  have h5 : ¬ p false 3 4 := fun t => c194 h h3 h2 h4 h1 t _x18
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11383 h t _x18 _x17 _x27 _x29)
  have h11 : ¬ p true 1 6 := fun t => c815 h t _x29 h7 h10 h9 h8
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c328 h h14 h2 t _x18 h12 _x10
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p false 5 6 := fun t => c11389 h t _x10 _x18 _x17 _x27 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c817 h t _x29 h7 h18 h8 h9
  have h20 : ¬ p true 1 5 := fun t => c805 h t _x29 h6 h9 h8 h18
  have h21 : ¬ p true 1 2 := fun t => c789 h _x29 t h8 h18 h10 h6
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c10500 h h20 t h21 h19 h11 h10 h18 h8 h16 _x27 h13)
  have h23 : ¬ p true 0 3 := fun t => c669 h t h22 h8 h18 h10 h6
  have h24 : ¬ p true 0 4 := fun t => c667 h t h22 h8 h18 h7 h6
  exact c888 h h23 h24 h13 _x27 h21 h19 h20 h11
theorem c11391 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h2 _x29 t _x17)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c11383 h t _x18 _x17 _x27 _x29)
  have h10 : ¬ p true 1 6 := fun t => c815 h t _x29 h4 h9 h5 h1
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c11388 h t _x18 _x17 _x27 _x29)
  have h12 : ¬ p false 3 4 := fun t => c194 h h6 h0 h11 h3 t _x18
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 1 5 := fun t => c11390 h t _x18 _x17 _x27 _x29
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c819 h h15 _x29 t h1 h5 h9
  have h17 : ¬ p true 5 6 := fun t => c805 h h15 _x29 h13 h5 h1 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c432 h h8 h0 h11 h3 t h18
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c785 h _x29 t h1 h20 h9 h4
  have h22 : ¬ p true 2 3 := fun t => c799 h h15 _x29 t h1 h20 h9
  have h23 : ¬ p true 2 5 := fun t => c809 h h15 _x29 h13 h20 h1 t
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c1605 h t h21 h22 h23 _x27 h10 h16 h17)
  exact c5792 h h24 _x29 h4 h25
theorem c11392 (_x32 : p true 1 6) (_x23 : p true 0 2) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h3 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h5 _x29 t _x17)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 4 6 := fun t => c217 h h0 _x23 h7 t _x32 _x29
  have h10 : ¬ p true 0 4 := fun t => c233 h t h0 _x29 _x32 h4 h7
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : ¬ p false 2 5 := fun t => c450 h h8 h2 t _x10 h6 h11
  exact c7391 h h3 _x7 _x10 h12 _x21 h13 _x3 h1 h5 h8 _x17
theorem c11393 (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c454 h _x6 _x2 t _x19 _x9 _x11
  have h1 : ¬ p false 1 3 := fun t => c620 h _x6 _x5 _x19 _x16 t _x11
  exact c1414 h _x7 _x13 h0 _x15 _x3 h1 _x17 _x18
theorem c11394 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : ¬ p false 2 3 := fun t => c86 h h2 h0 t _x16 h4 _x10
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p false 0 3 := fun t => c562 h h15 t _x16 h4 _x10 _x21
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p false 1 6 := fun t => c11393 h t h16 _x16 _x7 h8 h9 h0 h11 h4 _x17 h3 h15 h2
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 0 4 := fun t => c233 h t h17 _x29 h19 h12 h14
  have h21 : ¬ p true 0 2 := fun t => c11392 h h19 t h16 _x21 _x10 _x7 _x17 _x27 _x29
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c7391 h h11 _x7 _x10 h22 _x21 t h16 h9 h3 h15 _x17)
  have h24 : ¬ p false 4 6 := fun t => c450 h h15 h0 h23 _x10 h4 t
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c20 h h24 t)
  have h26 : ¬ p true 5 6 := fun t => c765 h _x29 h7 h14 h25 t h13
  have h27 : ¬ p true 1 5 := fun t => c763 h t h7 h14 h25 h10 h13
  have h28 : ¬ p true 2 5 := fun t => c811 h h19 _x29 h13 t h14 h25
  have h29 : ¬ p true 0 1 := fun t => c187 h h17 t h19 h25 h14 h6
  exact c1099 h h29 h21 h20 _x27 h27 h28 _x40 h26
theorem c11395 (_x16 : p false 3 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h4 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h6 _x29 t _x17)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c86 h h12 h3 t _x16 h7 _x10
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p false 5 6 := fun t => c11394 h t _x16 _x10 _x7 _x40 _x17 _x27 _x29
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c817 h t _x29 h8 h16 h5 h9
  have h18 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h9 t h16 h8
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c450 h h10 h3 t _x10 h7 h19
  have h21 : ¬ p false 1 3 := fun t => c610 h h10 h12 _x10 t _x16 h19
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c1414 h _x7 h6 h20 h4 t h21 _x17 h1)
  have h24 : ¬ p false 1 6 := fun t => c568 h h12 h23 _x16 h19 t _x10
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h26 : ¬ p true 3 4 := fun t => c755 h h25 h0 h9 t h8 h16
  exact c3743 h h8 h26 h0 h18 h17 h14 h2 _x29 h22 _x40 h16 h25
theorem c11396 (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h4 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h6 _x29 t _x17)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c1413 h _x7 h6 t h4 _x3 _x16 _x17 h2)
  have h13 : ¬ p false 1 6 := fun t => c454 h h10 h3 h12 _x19 h7 t
  have h14 : ¬ p false 4 6 := fun t => c450 h h10 h3 h12 _x10 h7 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h17 : ¬ p true 0 2 := fun t => c11392 h h15 t _x3 _x21 _x10 _x7 _x17 _x27 _x29
  have h18 : ¬ p true 5 6 := fun t => c755 h h15 h1 h9 h0 h8 t
  have h19 : ¬ p true 2 5 := fun t => c811 h h15 _x29 h8 t h9 h16
  exact c7616 h h15 h0 h19 _x27 h11 h5 h18 h17 h9 _x29 h8
theorem c11397 (_x21 : p false 5 6) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c11395 h t _x10 _x7 _x40 _x17 _x27 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h6 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h8 _x29 t _x17)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c11396 h t _x21 h0 _x10 _x7 h3 _x17 _x27 _x29)
  have h14 : ¬ p false 1 3 := fun t => c550 h h12 h13 t h9 h3 _x21
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c1412 h _x7 h8 t h6 h14 h0 _x17 h4)
  have h16 : ¬ p false 1 6 := fun t => c454 h h12 h5 h15 h3 h9 t
  have h17 : ¬ p false 4 6 := fun t => c450 h h12 h5 h15 _x10 h9 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : ¬ p true 5 6 := fun t => c755 h h18 h2 h11 h1 h10 t
  have h21 : ¬ p true 1 5 := fun t => c857 h h18 t h10 h1 h11 h7
  have h22 : ¬ p true 2 5 := fun t => c811 h h18 _x29 h10 t h11 h19
  have h23 : ¬ p true 2 3 := fun t => c3799 h h21 _x40 h2 h1 h7 t h11 _x29 h18 h19 h20 h22
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h25 : ¬ p false 0 1 := fun t => c54 h h13 t h9 h3 h15 h24
  have h26 : ¬ p false 0 4 := fun t => c120 h t h13 h24 h15 _x10 h9
  exact c1280 h h25 _x7 h14 h16 h26 h8 h0 h17
theorem c11398 (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h4 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h5 _x29 t _x17)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 3 4 := fun t => c11395 h t _x10 _x7 _x40 _x17 _x27 _x29
  have h11 : ¬ p false 5 6 := fun t => c11397 h t _x10 _x7 _x40 _x17 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c765 h _x29 h0 h8 t h12 h7
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c450 h h9 h3 t _x10 h6 h14
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c1412 h _x7 h5 h15 h4 t h10 _x17 h2)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c1413 h _x7 h5 h15 h4 t h10 _x17 h2)
  exact c554 h h9 h17 h16 _x10 h1 h14
theorem c11399 (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 3 := fun t => c622 h h2 h1 t _x16 h0 _x21
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p false 1 5 := fun t => c11398 h t _x7 _x40 _x17 _x27 _x29
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c763 h h11 h7 h6 t h9 h5
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h15 : ¬ p true 1 4 := fun t => c833 h h11 t h6 h14 h9 h5
  have h16 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h17 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h17 _x29 t _x17)
  have h19 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c11393 h t _x3 _x16 _x7 h0 h8 h1 h16 h18 _x17 h17 h2 h20
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1224 h t _x7 h10 h21 _x3 h3 _x17 h8)
  have h24 : ¬ p true 3 4 := fun t => c857 h h22 h11 h5 t h6 h14
  have h25 : ¬ p false 2 5 := fun t => c404 h h1 h23 h18 h13 _x21 t
  have h26 : ¬ p true 2 5 := fun t => c3374 h h4 h24 t h11 h9 h15 _x40 h12 h5 _x29 h22 h14
  exact c14 h h25 h26
theorem c11400 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c11398 h t _x7 _x40 _x17 _x27 _x29
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c763 h h6 h2 h1 t h4 h0
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h10 : ¬ p true 1 4 := fun t => c833 h h6 t h1 h9 h4 h0
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h13 _x29 t _x17)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c622 h h15 h12 t _x16 h11 _x21
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c11399 h t _x21 _x16 _x7 _x40 _x17 _x27 _x29)
  have h21 : ¬ p false 2 5 := fun t => c656 h h20 h12 t _x21 h8 _x16
  have h22 : ¬ p false 1 6 := fun t => c564 h h17 h20 _x16 h14 t _x21
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c3374 h h19 t h23 h6 h4 h10 _x40 h7 h0 _x29 h24 h9)
  exact c857 h h24 h6 h0 h25 h1 h9
theorem c11401 (_x42 : p true 5 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c11398 h t _x7 _x40 _x17 _x27 _x29
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c833 h h6 t h1 h0 h4 h2
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 4 6 := fun t => c763 h h6 h8 h1 t h4 h2
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : ¬ p true 3 4 := fun t => c805 h h6 _x29 t h1 h0 _x42
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c11077 h h11 _x40 h7 h9 _x42 t h2 h0 h8 _x27 h10)
  exact c11030 h h12 _x42 h9 h7 h6 _x40 h11 h4 h2 h0 h8 _x27 h10
theorem c11402 (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h3 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h5 _x29 t _x17)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 1 5 := fun t => c11398 h t _x7 _x40 _x17 _x27 _x29
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c11401 h t _x7 _x40 _x17 _x27 _x29
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c11400 h h13 t _x7 _x40 _x17 _x27 _x29
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c857 h t h11 h7 h15 h8 h4
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 2 5 := fun t => c454 h h9 h2 t h0 h6 h17
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c1412 h _x7 h5 h18 h3 t h14 _x17 h1)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1413 h _x7 h5 h18 h3 t h14 _x17 h1)
  exact c550 h h9 h20 h19 h6 h0 h13
theorem c11403 (_x10 : p false 1 5) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11402 h t _x40 _x17 _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 3 := fun t => c70 h h3 h0 h1 t _x16 h4
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h9 _x29 t _x17)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 5 6 := fun t => c430 h h11 h0 h1 h10 h4 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c817 h t _x29 h8 h13 h6 h7
  have h15 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h16 : ¬ p false 4 6 := fun t => c434 h h11 h0 h1 _x10 h4 t
  have h17 : ¬ p false 0 3 := fun t => c80 h t h0 h1 _x10 h4 _x16
  have h18 : ¬ p false 2 3 := fun t => c86 h h3 h0 t _x16 h10 _x10
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c1727 h h17 h5 h18 _x17 t h15 h16 h12)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h23 : ¬ p true 1 2 := fun t => c765 h _x29 t h7 h19 h13 h8
  have h24 : ¬ p true 1 5 := fun t => c793 h t _x29 h22 h7 h19 h13
  have h25 : ¬ p true 0 2 := fun t => c645 h h21 t h7 h19 h13 h8
  have h26 : ¬ p false 2 5 := fun t => c454 h h11 h0 t h4 h10 h20
  have h27 : ¬ p true 0 4 := fun t => c697 h t h21 h8 h13 h6 h7
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c893 h h25 h27 h2 _x27 h23 h14 h24 t)
  have h29 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  exact c811 h h28 _x29 h8 h29 h7 h19
theorem c11404 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11402 h t _x40 _x17 _x27 _x29)
  have h7 : ¬ p false 5 6 := fun t => c430 h h5 h1 h6 h4 h2 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c345 h _x24 t h0 h8 _x31 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p true 3 4 := fun t => c805 h _x31 _x29 t h10 h0 h8
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : ¬ p true 1 4 := fun t => c817 h t _x29 h12 h8 h0 h10
  have h14 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : ¬ p true 4 6 := fun t => c823 h _x31 _x29 h15 t h10 _x35
  have h18 : ¬ p true 0 1 := fun t => c289 h _x24 t _x31 _x35 h0 h15
  exact c1048 h h18 h9 h16 _x27 h13 h11 _x40 h17
theorem c11405 (_x24 : p true 0 3) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h3 _x29 t _x17)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c11402 h t _x40 _x17 _x27 _x29)
  have h7 : ¬ p false 5 6 := fun t => c430 h h5 h1 h6 h4 h2 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h10 : ¬ p true 3 4 := fun t => c805 h _x31 _x29 t h0 h9 h8
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 1 4 := fun t => c817 h t _x29 h11 h8 h9 h0
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p true 0 2 := fun t => c345 h _x24 t h9 h8 _x31 _x29
  have h16 : ¬ p true 0 4 := fun t => c697 h t _x24 h11 h8 h9 h0
  have h17 : ¬ p true 2 5 := fun t => c11404 h t _x24 _x31 _x40 _x17 _x27 _x29
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c494 h h5 h14 h18 h6 h4 t
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p true 1 2 := fun t => c765 h _x29 t h0 h20 h8 h11
  have h22 : ¬ p true 2 3 := fun t => c793 h _x31 _x29 t h0 h20 h8
  exact c1511 h h15 h21 h22 h17 h16 h12 h10 _x40
theorem c11406 (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h5 _x29 t _x17)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c11402 h t _x40 _x17 _x27 _x29)
  have h9 : ¬ p false 5 6 := fun t => c430 h h7 h3 h8 h6 h4 t
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c817 h t _x29 h2 h10 h0 h1
  have h12 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c11403 h t _x16 _x40 _x17 _x27 _x29
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c805 h h17 _x29 t h1 h0 h10
  have h19 : ¬ p true 0 3 := fun t => c11405 h t h17 _x40 _x17 _x27 _x29
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c114 h h15 h20 t h8 h6 h4
  have h22 : ¬ p false 2 5 := fun t => c122 h h15 h20 _x16 h6 h8 t
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h25 : ¬ p true 4 6 := fun t => c793 h h17 _x29 h23 h1 t h10
  have h26 : ¬ p true 1 6 := fun t => c3374 h h23 h18 h24 h17 h13 h11 _x40 h25 h2 _x29 t h0
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h25)
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h26)
  exact c438 h h15 h3 h8 h28 h27 h4
theorem c11407 (_x3 : ¬ p false 0 3) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h4 _x29 t _x17)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c11402 h t _x40 _x17 _x27 _x29)
  have h8 : ¬ p false 5 6 := fun t => c430 h h6 h2 h7 h5 h3 t
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h11 : ¬ p false 3 4 := fun t => c11406 h t _x40 _x17 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c805 h t _x29 h12 h1 h10 h9
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c434 h h6 h2 h7 h14 h3 t
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c765 h _x29 t h1 h16 h9 h0
  have h18 : ¬ p true 1 4 := fun t => c817 h t _x29 h0 h9 h10 h1
  have h19 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h20 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h22 : ¬ p true 0 4 := fun t => c697 h t h21 h0 h9 h10 h1
  have h23 : ¬ p true 0 2 := fun t => c645 h h21 t h1 h16 h9 h0
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c893 h h23 h22 h20 _x27 h17 h18 h13 t)
  have h26 : ¬ p true 2 5 := fun t => c811 h h25 _x29 h0 t h1 h16
  have h27 : ¬ p true 0 1 := fun t => c181 h h21 t h25 h10 h1 h12
  have h28 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h26)
  have h29 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h27)
  have h30 : ¬ p false 1 6 := fun t => c454 h h6 h2 h28 h3 h5 t
  have h31 : ¬ p false 2 3 := fun t => c5444 h h28 h24 h19 h14 h5 h6 h3 h29 h7 t
  exact c1717 h _x3 h31 h11 _x17 h30 h19 h15 h8
theorem c11408 (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h3 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h5 _x29 t _x17)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c11402 h t _x40 _x17 _x27 _x29)
  have h14 : ¬ p false 5 6 := fun t => c430 h h9 h2 h13 h6 h12 t
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c11406 h t _x40 _x17 _x27 _x29
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c805 h t _x29 h17 h8 h4 h15
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c434 h h9 h2 h13 h19 h12 t
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c11407 h t _x40 _x17 _x27 _x29)
  have h23 : ¬ p false 2 3 := fun t => c114 h h11 h22 t h13 h6 h12
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h25 : ¬ p true 2 5 := fun t => c2988 h h15 h8 h24 h21 h4 h1 h7 h17 t
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h25)
  have h27 : ¬ p false 1 6 := fun t => c454 h h9 h2 h26 h12 h6 t
  have h28 : ¬ p false 1 3 := fun t => c104 h h22 h2 h26 h12 h6 t
  exact c1712 h h28 h23 h16 _x17 h27 h3 h20 h14
theorem c11409 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x17 : ¬ p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c610 h _x6 _x5 _x10 t _x16 _x20
  have h1 : ¬ p false 0 3 := fun t => c568 h _x5 t _x16 _x20 _x11 _x10
  exact c1414 h _x7 _x13 _x14 _x15 h1 h0 _x17 _x18
theorem c11410 (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11408 h t _x17 _x27 _x29)
  have h5 : ¬ p true 1 5 := fun t => c819 h t _x29 h2 h0 h3 h4
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 1 6 := fun t => c815 h t _x29 h7 h4 h3 h0
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h11 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h12 _x29 t _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : ¬ p true 4 6 := fun t => c785 h _x29 h17 h0 t h4 h7
  have h19 : ¬ p true 5 6 := fun t => c761 h _x29 h17 h3 h4 t h2
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : ¬ p false 2 5 := fun t => c450 h h14 h10 t h6 h13 h20
  have h23 : ¬ p false 3 4 := fun t => c11409 h t h22 h20 _x7 h6 h9 h1 h11 _x17 h12 h14 h16
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c1412 h _x7 h12 h22 h11 t h23 _x17 h1)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c1413 h _x7 h12 h22 h11 t h23 _x17 h1)
  exact c552 h h16 h25 h24 h13 h20 h21
theorem c11411 (_x42 : p true 5 6) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h1 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11408 h t _x17 _x27 _x29)
  have h4 : ¬ p true 0 4 := fun t => c701 h t _x24 h2 h0 _x35 h3
  have h5 : ¬ p true 1 4 := fun t => c821 h t _x29 h2 h0 _x35 h3
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 1 5 := fun t => c819 h t _x29 h2 h0 h6 h3
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 1 6 := fun t => c815 h t _x29 h8 h3 h6 h0
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : ¬ p true 1 2 := fun t => c761 h _x29 t h6 h3 _x42 h2
  have h12 : ¬ p true 0 2 := fun t => c641 h _x24 t h6 h3 _x42 h2
  exact c893 h h12 h4 h10 _x27 h11 h5 h7 h9
theorem c11412 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c11410 h t _x17 _x27 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h2 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11408 h t _x17 _x27 _x29)
  have h6 : ¬ p true 1 5 := fun t => c819 h t _x29 h3 h1 h4 h5
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 1 6 := fun t => c815 h t _x29 h7 h5 h4 h1
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h10 _x29 t _x17)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p true 1 4 := fun t => c821 h t _x29 h3 h1 _x35 h5
  have h15 : ¬ p true 0 4 := fun t => c701 h t _x24 h3 h1 _x35 h5
  have h16 : ¬ p true 5 6 := fun t => c11411 h t _x35 _x24 _x17 _x27 _x29
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 4 6 := fun t => c432 h h13 h9 h0 h11 t h17
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c785 h _x29 t h1 h19 h5 h7
  have h21 : ¬ p true 0 2 := fun t => c665 h _x24 t h1 h19 h5 h7
  exact c893 h h21 h15 h12 _x27 h20 h14 h6 h8
theorem c11413 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c11410 h t _x17 _x27 _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11408 h t _x17 _x27 _x29)
  have h6 : ¬ p true 1 6 := fun t => c815 h t _x29 h2 h5 h4 h3
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c819 h t _x29 h9 h3 h4 h5
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h12 _x29 t _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h18 : ¬ p true 2 5 := fun t => c11412 h t h17 _x17 _x27 _x29
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c494 h h14 h16 h19 h1 h13 t
  have h21 : ¬ p false 4 5 := fun t => c454 h h14 h11 h19 t h13 h7
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c1618 h _x3 _x12 _x17 h8 t h12 h21 h20)
  have h24 : ¬ p true 1 2 := fun t => c785 h _x29 t h3 h22 h5 h2
  have h25 : ¬ p true 0 2 := fun t => c665 h h17 t h3 h22 h5 h2
  have h26 : ¬ p false 5 6 := fun t => c466 h h14 h23 h13 h1 h19 t
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c21 h h26 t)
  have h28 : ¬ p true 1 4 := fun t => c817 h t _x29 h2 h27 h3 h4
  exact c10500 h h10 h25 h24 h28 h6 h5 h27 h3 h0 _x27 h15
theorem c11414 (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c11410 h t _x17 _x27 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h2 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11408 h t _x17 _x27 _x29)
  have h6 : ¬ p true 1 5 := fun t => c819 h t _x29 h3 h1 h4 h5
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 1 6 := fun t => c815 h t _x29 h8 h5 h4 h1
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h12 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h13 _x29 t _x17)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c206 h h15 h11 t _x16 h14 h10
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c11413 h t h18 _x17 _x27 _x29)
  have h21 : ¬ p false 5 6 := fun t => c562 h h15 h20 _x16 h14 h7 t
  have h22 : ¬ p false 2 5 := fun t => c122 h h17 h20 _x16 h14 h0 t
  have h23 : ¬ p false 4 6 := fun t => c568 h h17 h20 _x16 t h10 h7
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h25 : ¬ p false 0 1 := fun t => c5002 h h2 h23 h22 h12 h20 h11 t
  have h26 : ¬ p true 1 4 := fun t => c817 h t _x29 h8 h24 h1 h4
  have h27 : ¬ p true 1 2 := fun t => c761 h _x29 t h4 h5 h24 h3
  have h28 : p true 0 1 := Classical.byContradiction (fun t => c1 h h25 t)
  have h29 : p true 0 2 := Classical.byContradiction (fun t => c10500 h h6 t h27 h26 h9 h5 h24 h1 h19 _x27 h16)
  exact c45 h h29 h28 _x29 h8 h5 h4
theorem c11415 (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 4 := fun t => c11414 h t _x17 _x27 _x29
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c11410 h t _x17 _x27 _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11408 h t _x17 _x27 _x29)
  have h7 : ¬ p true 1 6 := fun t => c815 h t _x29 h3 h6 h5 h4
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h12 _x29 t _x17)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c11413 h _x3 t _x17 _x27 _x29)
  have h19 : ¬ p true 2 5 := fun t => c11412 h t h17 _x17 _x27 _x29
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c494 h h14 h16 h20 h2 h13 t
  have h22 : ¬ p false 4 5 := fun t => c454 h h14 h11 h20 t h13 h8
  have h23 : ¬ p false 1 3 := fun t => c376 h h14 h16 h20 h18 t h8
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c1623 h _x3 h23 _x17 h9 t h12 h22 h21)
  have h26 : ¬ p true 5 6 := fun t => c2314 h _x27 h1 h3 h10 h6 h24 t
  have h27 : ¬ p false 5 6 := fun t => c466 h h14 h25 h13 h2 h20 t
  exact c21 h h27 h26
theorem c11416 (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 0 3 := fun t => c11412 h h0 t _x17 _x27 _x29
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11408 h t _x17 _x27 _x29)
  have h3 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h6 : ¬ p true 1 4 := fun t => c821 h t _x29 h4 h5 h0 h2
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11415 h t _x17 _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 1 5 := fun t => c819 h t _x29 h4 h5 h8 h2
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p true 1 6 := fun t => c815 h t _x29 h10 h2 h8 h5
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h13 : ¬ p false 2 6 := fun t => c11328 h t _x17 _x27 _x29
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h16 : ¬ p false 0 1 := fun t => c5002 h h3 _x20 _x14 h13 h7 h12 t
  have h17 : ¬ p true 1 2 := fun t => c785 h _x29 t h5 h15 h2 h10
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c898 h t h1 h14 _x27 h17 h6 h9 h11)
  exact c45 h h19 h18 _x29 h10 h2 h8
theorem c11417 (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c11415 h t _x17 _x27 _x29)
  have h1 : ¬ p false 3 4 := fun t => c11414 h t _x17 _x27 _x29
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c11410 h t _x17 _x27 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11408 h t _x17 _x27 _x29)
  have h5 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h9 _x29 t _x17)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c11416 h t _x14 _x17 _x27 _x29)
  have h18 : ¬ p false 5 6 := fun t => c432 h h15 h7 h3 h10 h17 t
  have h19 : ¬ p false 2 3 := fun t => c234 h h13 h0 t h3 h10 h17
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  exact c2973 h h12 h20 h21 h16 h8 h4 h6 h11 h2
theorem c11418 (_x17 : ¬ p false 3 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7543 h h0 _x29 t _x17)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c11301 h t _x17 _x27 _x29)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c11371 h t _x17 _x27 _x29)
  have h9 : ¬ p false 3 6 := fun t => c11391 h t _x17 _x27 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11408 h t _x17 _x27 _x29)
  have h12 : ¬ p true 1 6 := fun t => c815 h t _x29 h5 h11 h1 h7
  have h13 : ¬ p true 1 5 := fun t => c819 h t _x29 h10 h7 h1 h11
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h16 : p false 1 2 := Classical.byContradiction (fun t => c11410 h t _x17 _x27 _x29)
  have h17 : ¬ p false 3 4 := fun t => c11414 h t _x17 _x27 _x29
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c11415 h t _x17 _x27 _x29)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c11417 h t _x17 _x27 _x29)
  have h21 : ¬ p false 4 6 := fun t => c494 h h2 h4 h20 h16 h6 t
  have h22 : ¬ p false 4 5 := fun t => c454 h h2 h8 h20 t h6 h14
  have h23 : ¬ p false 2 3 := fun t => c358 h h2 h19 t h20 h15 h14
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h25 : ¬ p true 5 6 := fun t => c2314 h _x27 h18 h5 h10 h11 h24 t
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h25)
  have h27 : ¬ p false 0 4 := fun t => c466 h h2 t h6 h16 h20 h26
  have h28 : ¬ p false 1 3 := fun t => c346 h h2 h19 t h16 h20 h26
  exact c1613 h h28 h23 _x17 h9 h27 h0 h22 h21
theorem c11419 (_x16 : p false 3 4) (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : ¬ p false 0 1 := fun t => c514 h _x6 t _x9 _x16 _x17 _x21
  have h3 : ¬ p false 1 6 := fun t => c616 h _x6 _x5 _x17 _x16 _x9 t
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c1176 h h2 _x8 t h3 _x2 _x12 _x13 _x14)
  have h7 : ¬ p true 3 6 := fun t => c305 h h1 h4 h5 t _x38 h0
  have h8 : ¬ p false 3 6 := fun t => c612 h _x6 _x5 h6 _x9 _x16 t
  exact c18 h h8 h7
theorem c11420 (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h0
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c11419 h t _x8 _x21 h1 _x38 _x14 _x9 _x2 h4 h5 h7 h9
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c1435 h _x2 _x7 h5 _x14 _x3 _x8 h10 t)
  have h13 : ¬ p false 0 1 := fun t => c518 h h7 t _x9 _x19 h4 h12
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c43 h t h14 _x29 _x38 h2 h6
  have h16 : ¬ p true 1 5 := fun t => c61 h h3 h14 t h2 h6 h11
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  exact c590 h h7 h17 _x9 h18 h4 h12
theorem c11421 (_x21 : p false 5 6) (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c11420 h t _x21 _x38 _x14 _x3 _x9 _x2 _x7 _x19 _x27 _x29)
  have h7 : ¬ p false 0 4 := fun t => c586 h h3 t _x9 h6 h2 _x21
  have h8 : ¬ p false 3 6 := fun t => c618 h h3 h5 _x19 _x9 h6 t
  have h9 : ¬ p false 4 6 := fun t => c614 h h3 h5 h2 h6 _x9 t
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  exact c193 h h10 h0 h1 _x29 h11 h12
theorem c11422 (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c11421 h t _x38 _x14 _x3 _x9 _x2 _x7 _x19 _x27 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c765 h _x29 h3 h6 t h11 _x38
  have h13 : ¬ p true 1 6 := fun t => c337 h h1 h2 h0 h11 t _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p false 1 3 := fun t => c614 h h7 h9 h4 t _x9 h14
  have h17 : ¬ p false 3 4 := fun t => c616 h h7 h9 h4 t _x9 h15
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c1435 h _x2 _x7 h5 _x14 _x3 h16 h17 t)
  have h19 : ¬ p false 0 1 := fun t => c518 h h7 t _x9 _x19 h4 h18
  have h20 : ¬ p false 0 4 := fun t => c592 h h9 t _x9 h15 h18 h4
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  exact c43 h h22 h21 _x29 _x38 h0 h6
theorem c11423 (_x10 : ¬ p false 1 5) (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x8 : ¬ p false 1 3) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c1176 h _x1 _x8 _x10 _x11 _x2 t _x13 _x14)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1173 h _x1 _x8 _x10 _x11 _x2 _x13 _x14 t)
  exact c740 h _x6 _x5 _x19 _x16 h0 h1
theorem c11424 (_x16 : p false 3 4) (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x38 : ¬ p true 3 5) (_x14 : ¬ p false 2 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c514 h h5 t _x9 _x16 h2 _x21
  have h9 : ¬ p false 1 6 := fun t => c616 h h5 h7 h2 _x16 _x9 t
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 5 6 := fun t => c337 h _x24 h1 h0 t h11 _x29
  have h13 : ¬ p true 4 6 := fun t => c217 h _x24 h1 h4 t h11 _x29
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c11423 h t h9 h8 _x16 _x8 _x14 _x2 _x19 h3 h5 h7)
  have h15 : ¬ p false 3 6 := fun t => c612 h h5 h7 h14 _x9 _x16 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c333 h _x24 h1 h0 t h11 h16
  have h18 : ¬ p true 3 4 := fun t => c185 h h1 h10 h11 h16 t h4
  have h19 : ¬ p true 0 4 := fun t => c247 h t _x24 h16 h11 _x28 h4
  have h20 : ¬ p true 1 4 := fun t => c213 h _x24 h1 h4 t h11 h16
  exact c1799 h h19 h20 h18 h13 h6 h17 _x38 h12
theorem c11425 (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x22 : p true 0 1) (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c181 h _x24 _x22 _x32 t _x34 _x37
  have h1 : ¬ p true 3 6 := fun t => c185 h _x23 _x22 _x32 t _x37 _x34
  exact c1898 h _x26 _x31 _x38 _x40 _x27 h0 h1 _x41
theorem c11426 (_x41 : ¬ p true 4 6) (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x22 : p true 0 1) (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 1 6 := fun t => c11425 h t _x41 _x31 _x22 _x37 _x38 _x24 _x23 _x40 h0 _x27 h1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c1899 h h1 _x31 _x38 _x40 _x27 h2 t _x41)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c1900 h h1 _x31 _x38 _x40 _x27 h2 t _x41)
  exact c163 h _x25 _x22 _x29 h3 h4 h0
theorem c11427 (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 3 5 := fun t => c11422 h t _x14 _x3 _x9 _x2 _x7 h0 _x27 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : ¬ p false 3 4 := fun t => c11424 h t _x8 _x21 h1 _x14 h3 _x9 _x2 h5 h0 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c1435 h _x2 _x7 h7 _x14 _x3 _x8 h11 t)
  have h14 : ¬ p false 0 1 := fun t => c518 h h9 t _x9 h0 h6 h13
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c61 h h3 h15 t h2 h8 h12
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c590 h h9 t _x9 h17 h6 h13
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c11426 h t h19 h16 h15 h12 h1 h3 h4 _x40 _x27 _x29)
  have h21 : ¬ p true 1 6 := fun t => c217 h h3 h4 h8 h20 t _x29
  have h22 : ¬ p true 3 6 := fun t => c165 h h4 h15 _x29 t h20 h8
  have h23 : ¬ p true 2 6 := fun t => c161 h h4 h15 _x29 h12 h20 t
  exact c1901 h h10 h16 h1 _x40 _x27 h21 h23 h22
theorem c11428 (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c11427 h t _x21 _x14 _x3 _x9 _x2 _x7 _x40 _x27 _x29)
  have h8 : ¬ p false 0 4 := fun t => c586 h h4 t _x9 h7 h3 _x21
  have h9 : ¬ p false 3 6 := fun t => c618 h h4 h6 h2 _x9 h7 t
  have h10 : ¬ p false 4 6 := fun t => c614 h h4 h6 h3 h7 _x9 t
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  exact c193 h h11 h0 h1 _x29 h12 h13
theorem c11429 (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 3 5 := fun t => c11422 h t _x14 _x3 _x9 _x2 _x7 h3 _x27 _x29
  have h12 : ¬ p false 5 6 := fun t => c11428 h t _x14 _x3 _x9 _x2 _x7 _x40 _x27 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c337 h h0 h1 h10 h13 t _x29
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c616 h h7 h9 h4 t _x9 h15
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c777 h _x29 h2 h10 h13 t h17
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c614 h h7 h9 h4 t _x9 h19
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c1435 h _x2 _x7 h5 _x14 _x3 h20 h16 t)
  have h22 : ¬ p false 0 1 := fun t => c518 h h7 t _x9 h3 h4 h21
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1 h h22 t)
  have h24 : ¬ p true 1 5 := fun t => c61 h h0 h23 t h10 h6 h17
  have h25 : ¬ p true 3 6 := fun t => c269 h h0 h23 h2 h10 h13 t
  exact c10719 h h24 h11 h14 h1 h17 h25 h18 h23 _x27 _x29
theorem c11430 (_x16 : p false 3 4) (_x8 : ¬ p false 1 3) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c616 h _x6 _x5 _x17 _x16 _x9 t
  have h1 : ¬ p false 1 5 := fun t => c612 h _x6 _x5 t _x9 _x16 _x18
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c1175 h _x1 _x8 h1 h0 _x2 _x12 _x13 t)
  have h4 : ¬ p true 0 4 := fun t => c127 h t _x24 _x38 h2 _x28 _x34
  have h5 : ¬ p false 0 4 := fun t => c718 h _x6 t _x16 _x17 _x14 h3
  exact c4 h h5 h4
theorem c11431 (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c10715 h _x38 t _x28 _x23 _x25 _x37 _x39 _x41 _x22 h1 _x27 h3)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c10718 h _x38 t _x28 _x23 _x25 _x37 _x39 _x41 _x22 h1 _x27 h3)
  exact c233 h _x25 _x24 _x29 h5 h4 h2
theorem c11432 (_x39 : p true 3 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 1 6 := fun t => c247 h _x25 _x24 _x39 t _x28 h0
  have h2 : ¬ p true 2 6 := fun t => c151 h _x25 _x22 _x28 t _x39 _x37
  exact c11211 h _x25 _x39 h1 _x28 _x22 h2 _x33 _x38 _x27 _x29
theorem c11433 (_x18 : p false 3 6) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h0
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c518 h h7 t _x9 h3 h4 _x18
  have h11 : ¬ p false 1 3 := fun t => c618 h h7 h9 h3 _x9 t _x18
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h13 : ¬ p false 3 4 := fun t => c11430 h t h11 h10 _x18 h1 _x38 _x14 _x24 _x9 _x2 _x28 h4 h5 h6 h7 h9
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c65 h h0 h12 t _x38 h14 h6
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c590 h h7 t _x9 h16 h4 _x18
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c43 h h18 h12 _x29 _x38 t h6
  have h20 : ¬ p true 3 6 := fun t => c11432 h t h18 h14 h12 h2 _x38 _x24 _x28 _x27 _x29
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c11431 h h20 t h18 h14 h12 _x38 _x24 h0 _x28 _x27 _x29)
  have h22 : ¬ p true 1 6 := fun t => c217 h _x24 h0 h6 h21 t _x29
  have h23 : ¬ p true 2 6 := fun t => c161 h h0 h12 _x29 h14 h21 t
  exact c1906 h h8 h15 h19 _x40 _x27 h22 h23 h20
theorem c11434 (_x16 : p false 3 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c514 h h2 t _x9 _x16 h0 _x21
  have h6 : ¬ p false 1 6 := fun t => c616 h h2 h4 h0 _x16 _x9 t
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : ¬ p true 4 6 := fun t => c165 h _x23 h7 _x29 _x39 t h1
  have h10 : ¬ p true 5 6 := fun t => c321 h _x24 _x23 _x28 h8 t _x38
  have h11 : ¬ p true 3 4 := fun t => c185 h _x23 h7 h8 _x39 t h1
  have h12 : ¬ p true 0 4 := fun t => c247 h t _x24 _x39 h8 _x28 h1
  have h13 : ¬ p true 2 5 := fun t => c305 h _x23 h7 h8 _x39 _x38 t
  have h14 : ¬ p true 1 4 := fun t => c213 h _x24 _x23 h1 t h8 _x39
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c1800 h h12 h14 h11 h9 h3 t h13 h10)
  have h17 : ¬ p false 2 6 := fun t => c718 h h2 h15 _x16 h0 _x14 t
  have h18 : ¬ p true 2 6 := fun t => c341 h _x24 _x23 t h8 h16 _x38
  exact c15 h h17 h18
theorem c11435 (_x15 : p false 2 6) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 0 1 := fun t => c398 h h3 t _x9 _x19 _x14 _x15
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c65 h _x23 h5 t _x38 _x37 h2
  have h7 : ¬ p true 0 4 := fun t => c11432 h _x39 t _x37 h5 h1 _x38 _x24 _x28 _x27 _x29
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  exact c470 h h3 h9 _x9 h8 _x14 _x15
theorem c11436 (_x38 : p true 3 5) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11429 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c11433 h t _x38 h0 h1 _x9 _x2 h3 _x40 _x27 _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c11434 h t h11 _x38 _x21 h0 h1 _x9 h2 h3 _x27 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 2 6 := fun t => c11435 h t h13 h11 _x38 h0 h1 _x9 h2 h3 h4 _x27 _x29
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c1430 h _x2 _x7 h6 h14 _x3 t h12 h10)
  have h16 : ¬ p false 0 4 := fun t => c586 h h7 t _x9 h15 h5 _x21
  have h17 : ¬ p false 4 6 := fun t => c614 h h7 h9 h5 h15 _x9 t
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  exact c193 h h18 h2 h3 _x29 h11 h19
theorem c11437 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x38 : ¬ p true 3 5) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 1 3 := fun t => c618 h h0 h2 h3 _x9 t _x18
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 0 1 := fun t => c518 h h0 t _x9 h3 h5 _x18
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : ¬ p false 1 6 := fun t => c616 h h0 h2 h5 _x16 _x9 t
  have h11 : ¬ p false 1 5 := fun t => c612 h h0 h2 t _x9 _x16 _x18
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : ¬ p true 4 6 := fun t => c217 h _x24 h7 h9 t h12 _x29
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c730 h h0 h2 _x14 t _x16 h15
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c1175 h h6 h4 h11 h10 _x2 h16 h8 t)
  have h18 : ¬ p false 0 4 := fun t => c718 h h0 t _x16 h5 _x14 h17
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c113 h h19 _x24 _x29 h13 t h9
  have h21 : ¬ p true 3 6 := fun t => c247 h h19 _x24 t h12 _x28 h9
  have h22 : ¬ p true 2 6 := fun t => c233 h h19 _x24 _x29 h12 t h9
  exact c1893 h h1 h20 _x38 _x40 _x27 h22 h21 h14
theorem c11438 (_x35 : ¬ p true 2 5) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c1893 h _x26 _x35 _x38 _x40 _x27 t _x39 _x41)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1894 h _x26 _x35 _x38 _x40 _x27 t _x39 _x41)
  exact c181 h _x24 _x22 h1 h0 _x34 _x37
theorem c11439 (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c11438 h t _x39 _x41 _x37 _x22 _x38 _x24 _x40 h0 _x27 h1)
  have h3 : ¬ p true 1 5 := fun t => c61 h _x24 _x22 t h2 h0 _x37
  have h4 : ¬ p true 1 6 := fun t => c11425 h t _x41 h3 _x22 _x37 _x38 _x24 _x23 _x40 h0 _x27 h1
  exact c10719 h h3 _x38 h4 _x23 _x37 _x39 _x41 _x22 _x27 _x29
theorem c11440 (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x18 : p false 3 6) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 0 1 := fun t => c518 h h0 t _x9 h1 h2 _x18
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11439 h t _x41 _x37 h4 _x38 _x24 _x23 _x40 _x27 _x29)
  have h9 : ¬ p true 1 6 := fun t => c185 h _x23 h4 t h8 _x37 h5
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c592 h h7 t _x9 h10 _x18 h2
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c11426 h _x41 h12 t h4 _x37 _x38 _x24 _x23 _x40 _x27 _x29)
  have h14 : ¬ p true 2 5 := fun t => c99 h h12 _x23 t h13 _x29 _x37
  have h15 : ¬ p true 2 6 := fun t => c151 h h12 h4 _x28 t h8 _x37
  exact c1895 h h6 h14 _x38 _x40 _x27 h9 h15 _x41
theorem c11441 (_x18 : p false 3 6) (_x38 : ¬ p true 3 5) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : ¬ p false 0 1 := fun t => c518 h h4 t _x9 h1 h2 _x18
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c11437 h t _x18 _x38 _x14 _x24 _x9 _x2 _x28 _x40 _x27 _x29
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c11440 h t h9 _x18 _x38 _x24 _x9 h0 _x28 _x40 _x27 _x29)
  have h11 : ¬ p true 1 6 := fun t => c217 h _x24 h0 h3 h10 t _x29
  have h12 : ¬ p true 3 6 := fun t => c165 h h0 h7 _x29 t h10 h3
  have h13 : ¬ p true 2 6 := fun t => c161 h h0 h7 _x29 h9 h10 t
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c1901 h h5 t _x38 _x40 _x27 h11 h13 h12)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c1896 h h5 t _x38 _x40 _x27 h11 h13 h12)
  exact c61 h _x24 h7 h14 h15 h3 h9
theorem c11442 (_x16 : p false 3 4) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c514 h h4 t _x9 _x16 h1 _x21
  have h8 : ¬ p false 1 6 := fun t => c616 h h4 h6 h1 _x16 _x9 t
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 4 6 := fun t => c165 h h0 h9 _x29 _x39 t h3
  have h12 : ¬ p true 3 4 := fun t => c185 h h0 h9 h10 _x39 t h3
  have h13 : ¬ p true 0 4 := fun t => c247 h t _x24 _x39 h10 _x28 h3
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : ¬ p false 1 3 := fun t => c614 h h4 h6 h1 t _x9 h14
  have h17 : ¬ p false 2 3 := fun t => c730 h h4 h6 _x14 t _x16 h14
  have h18 : ¬ p false 2 6 := fun t => c718 h h4 h15 _x16 h1 _x14 t
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c1175 h h7 h16 t h8 _x2 h17 h2 h18)
  exact c10996 h h0 h21 _x9 h12 _x39 h1 h9 h19 h20 _x28 _x27 _x29
theorem c11443 (_x41 : ¬ p true 4 6) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11429 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29)
  have h3 : ¬ p true 3 5 := fun t => c11436 h t _x21 _x3 _x9 _x2 _x7 _x40 _x27 _x29
  have h4 : ¬ p false 3 6 := fun t => c11441 h t h3 h2 h1 _x9 _x2 h0 _x40 _x27 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c11442 h t h5 _x21 h2 h1 _x9 _x2 h0 _x27 _x29
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h17 : ¬ p false 1 3 := fun t => c614 h h13 h15 h10 t _x9 h16
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c1430 h _x2 _x7 h11 t _x3 h17 h6 h4)
  have h19 : ¬ p false 0 1 := fun t => c398 h h13 t _x9 h9 h2 h18
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c185 h h8 h20 t h5 h7 h12
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 0 4 := fun t => c472 h h15 t _x9 h22 h18 h2
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h23 t)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c11426 h _x41 h24 t h20 h7 h3 h1 h8 _x40 _x27 _x29)
  have h26 : ¬ p true 2 5 := fun t => c99 h h24 h8 t h25 _x29 h7
  have h27 : ¬ p true 2 6 := fun t => c151 h h24 h20 h0 t h5 h7
  exact c1895 h h14 h26 h3 _x40 _x27 h21 h27 _x41
theorem c11444 (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11429 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 3 5 := fun t => c11436 h t _x21 _x3 _x9 _x2 _x7 _x40 _x27 _x29
  have h10 : ¬ p false 3 6 := fun t => c11441 h t h9 h0 h1 _x9 _x2 h3 _x40 _x27 _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c11442 h t h11 _x21 h0 h1 _x9 _x2 h3 _x27 _x29
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c11443 h t _x21 _x3 _x9 _x2 _x7 _x40 _x27 _x29)
  have h14 : ¬ p true 1 6 := fun t => c217 h h1 h2 h7 h13 t _x29
  have h15 : ¬ p true 0 1 := fun t => c165 h h2 t _x29 h11 h13 h7
  have h16 : ¬ p true 0 4 := fun t => c193 h t h2 h3 _x29 h11 h13
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h20 : ¬ p false 2 6 := fun t => c398 h h8 h18 _x9 h4 h0 t
  have h21 : ¬ p false 1 3 := fun t => c604 h h8 h19 h4 h5 t h17
  exact c1430 h _x2 _x7 h6 h20 _x3 h21 h12 h10
theorem c11445 (_x38 : p true 3 5) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c11444 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11429 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h4
  have h14 : ¬ p false 3 6 := fun t => c11433 h t _x38 h2 h3 _x9 _x2 h5 _x40 _x27 _x29
  have h15 : ¬ p true 4 6 := fun t => c765 h _x29 h5 h9 t h1 _x38
  have h16 : ¬ p true 1 6 := fun t => c321 h h3 h4 h5 t h1 _x38
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h21 : ¬ p true 0 1 := fun t => c7930 h t _x27 h11 h4 h15 h1 _x40 h17 h18 _x29 _x38
  have h22 : ¬ p false 1 3 := fun t => c614 h h10 h12 h7 t _x9 h19
  have h23 : ¬ p false 3 4 := fun t => c616 h h10 h12 h7 t _x9 h20
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c1430 h _x2 _x7 h8 t _x3 h22 h23 h14)
  exact c398 h h10 h24 _x9 h6 h2 h25
theorem c11446 (_x16 : p false 3 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c317 h _x24 _x23 _x28 t _x42 _x39
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c616 h h4 h6 h2 _x16 _x9 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c217 h _x24 _x23 h3 t h8 _x29
  have h10 : ¬ p true 0 4 := fun t => c247 h t _x24 _x39 h8 _x28 h3
  have h11 : ¬ p true 1 4 := fun t => c213 h _x24 _x23 h3 t h8 _x39
  have h12 : ¬ p true 2 5 := fun t => c337 h _x24 _x23 t _x42 h8 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c1801 h h10 h11 t h9 h5 h0 h12 _x38)
  have h15 : ¬ p false 0 1 := fun t => c526 h h4 t h1 h2 _x16 h13
  have h16 : ¬ p true 0 1 := fun t => c11425 h h8 h9 h0 t h14 _x38 _x24 _x23 _x40 h3 _x27 h5
  exact c1 h h15 h16
theorem c11447 (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p false 5 6 := fun t => c11444 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c11445 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c11429 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29)
  have h7 : ¬ p false 3 6 := fun t => c11441 h t h5 h6 h2 _x9 _x2 h0 _x40 _x27 _x29
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c11446 h t h8 h5 h4 h2 _x9 h1 h0 _x40 _x27 _x29
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c317 h h2 h1 h0 t h4 h8
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h15 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h17 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h20 : ¬ p false 1 3 := fun t => c614 h h16 h18 h14 t _x9 h19
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c1430 h _x2 _x7 h15 t _x3 h20 h9 h7)
  have h22 : ¬ p false 0 1 := fun t => c398 h h16 t _x9 h13 h6 h21
  have h23 : ¬ p false 0 4 := fun t => c470 h h16 t _x9 h12 h6 h21
  have h24 : p true 0 1 := Classical.byContradiction (fun t => c1 h h22 t)
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h23 t)
  exact c11426 h _x41 h25 h11 h24 h10 h5 h2 h1 _x40 _x27 _x29
theorem c11448 (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c11429 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29)
  have h9 : ¬ p false 5 6 := fun t => c11444 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c11445 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29
  have h12 : ¬ p false 3 6 := fun t => c11441 h t h11 h8 h7 _x9 _x2 h1 _x40 _x27 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 3 4 := fun t => c11446 h t h13 h11 h10 h7 _x9 h0 h1 _x40 _x27 _x29
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c11447 h t _x3 _x9 _x2 _x7 _x40 _x27 _x29)
  have h16 : ¬ p true 1 6 := fun t => c217 h h7 h0 h5 h15 t _x29
  have h17 : ¬ p true 0 1 := fun t => c165 h h0 t _x29 h13 h15 h5
  have h18 : ¬ p true 0 4 := fun t => c193 h t h0 h1 _x29 h13 h15
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h22 : ¬ p false 2 6 := fun t => c398 h h6 h20 _x9 h2 h8 t
  have h23 : ¬ p false 1 3 := fun t => c604 h h6 h21 h2 h3 t h19
  exact c1430 h _x2 _x7 h4 h22 _x3 h23 h14 h12
theorem c11449 (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 1 6 := fun t => c574 h h1 _x3 h2 _x19 _x9 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h5
  have h11 : ¬ p true 4 6 := fun t => c811 h h4 _x29 _x38 h0 h7 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c614 h h1 h9 h2 t _x9 h12
  have h14 : ¬ p false 1 5 := fun t => c570 h h1 _x3 h2 t _x9 h12
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1176 h t h13 h14 h3 _x2 h10 h6 _x14)
  have h17 : ¬ p true 3 6 := fun t => c11235 h h4 h15 t h5 h0 _x28 _x38 h7 _x27 h8
  have h18 : ¬ p false 3 6 := fun t => c518 h h1 h16 _x9 _x19 h2 t
  exact c18 h h18 h17
theorem c11450 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  have h1 : ¬ p false 1 5 := fun t => c612 h _x6 _x5 t _x9 _x16 _x18
  exact c11423 h h1 _x11 _x1 _x16 h0 _x14 _x2 _x19 _x13 _x6 _x5
theorem c11451 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  have h1 : ¬ p false 0 1 := fun t => c518 h _x6 t _x9 _x19 _x17 _x18
  have h2 : ¬ p false 1 6 := fun t => c574 h _x6 _x3 _x17 _x19 _x9 t
  have h3 : ¬ p false 1 5 := fun t => c570 h _x6 _x3 _x17 t _x9 _x20
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c1176 h h1 h0 h3 h2 _x2 t _x13 _x14)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c1173 h h1 h0 h3 h2 _x2 _x13 _x14 t)
  exact c678 h _x5 _x3 h4 h5 _x20 _x19
theorem c11452 (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 1 6 := fun t => c574 h h1 _x3 h2 _x19 _x9 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c518 h h1 t _x9 _x19 h2 _x18
  have h11 : ¬ p false 1 3 := fun t => c618 h h1 h9 _x19 _x9 t _x18
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h13 : ¬ p false 3 4 := fun t => c11450 h t h10 _x18 _x14 h3 _x9 _x2 _x19 h6 h1 h9
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c803 h h4 _x29 h14 h7 h0 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c11451 h t _x18 _x14 _x3 _x9 _x2 _x19 h2 h6 h1 h9
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c1280 h h10 _x7 h11 h3 t h6 h13 h17)
  have h20 : ¬ p true 2 3 := fun t => c189 h h5 h12 h4 h18 h14 t
  have h21 : ¬ p false 1 5 := fun t => c590 h h1 h19 _x9 t h2 _x18
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c9256 h h3 h6 h16 h19 _x2 t h2 h21 h1 _x14 h10)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  exact c724 h h1 h19 _x19 h2 h23 h22
theorem c11453 (_x41 : ¬ p true 4 6) (_x39 : p true 3 6) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 1 6 := fun t => c574 h h1 _x3 h3 h2 _x9 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : ¬ p false 1 3 := fun t => c614 h h1 h10 h3 t _x9 h11
  have h13 : ¬ p false 1 5 := fun t => c570 h h1 _x3 h3 t _x9 h11
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c333 h t h6 h0 h14 h5 _x39
  have h16 : ¬ p true 3 4 := fun t => c853 h h5 h14 h0 h8 t _x39
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c11423 h h13 h4 t h17 h12 _x14 _x2 h2 h7 h1 h10)
  have h19 : ¬ p false 5 6 := fun t => c524 h _x3 h18 _x9 h11 t h3
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 0 1 := fun t => c285 h h6 t _x29 _x39 h20 h0
  have h22 : ¬ p true 1 4 := fun t => c825 h t _x29 _x39 h20 h0 h8
  exact c1043 h h21 h15 h9 _x27 h22 h16 _x40 _x41
theorem c11454 (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11448 h t _x9 _x2 _x7 _x40 _x27 _x29)
  have h4 : ¬ p false 1 6 := fun t => c574 h h0 h3 h2 h1 _x9 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 3 5 := fun t => c11449 h t _x14 h3 _x9 _x2 h7 h1 _x27 _x29
  have h12 : ¬ p false 3 6 := fun t => c11452 h t _x14 h3 _x9 _x2 _x7 h1 _x27 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c11453 h t h13 _x14 h3 _x9 _x2 _x40 _x27 _x29)
  have h15 : ¬ p true 0 3 := fun t => c217 h t h6 h9 h14 h5 _x29
  have h16 : ¬ p true 0 1 := fun t => c165 h h6 t _x29 h13 h14 h9
  have h17 : ¬ p true 0 4 := fun t => c193 h t h6 h7 _x29 h13 h14
  have h18 : ¬ p true 1 5 := fun t => c823 h t _x29 h13 h14 h9 h10
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1093 h h16 h15 h17 _x27 h18 h11 _x40 t)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : ¬ p true 3 4 := fun t => c777 h _x29 h7 h10 h19 h14 t
  have h22 : ¬ p false 4 6 := fun t => c570 h h0 h3 h2 h20 _x9 t
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c1572 h _x2 _x7 h8 _x14 h4 h12 h22 t)
  exact c562 h h0 h3 h23 _x9 h20 h24
theorem c11455 (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 0 1 := fun t => c518 h h0 t _x9 h1 h2 _x18
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c618 h h0 h6 h1 _x9 t _x18
  have h8 : ¬ p false 1 6 := fun t => c574 h h0 _x3 h2 h1 _x9 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h14 : ¬ p false 1 5 := fun t => c570 h h0 _x3 h2 t _x9 h13
  have h15 : ¬ p false 2 3 := fun t => c674 h h0 _x3 t _x14 h1 h13
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c1175 h h3 h7 h14 h8 _x2 h15 h11 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h19 : ¬ p false 0 4 := fun t => c700 h t _x3 _x18 h17 _x14 h1
  have h20 : ¬ p false 3 4 := fun t => c686 h h0 _x3 t h1 _x14 h17
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h23 : ¬ p true 3 5 := fun t => c63 h h21 h4 h16 t h18 h12
  have h24 : ¬ p true 3 6 := fun t => c183 h h21 h4 h9 t h18 h12
  have h25 : ¬ p true 2 6 := fun t => c219 h h21 h10 t h9 _x29 h22
  have h26 : ¬ p true 2 5 := fun t => c99 h h21 h10 t h16 _x29 h22
  exact c1893 h h5 h26 h23 _x40 _x27 h25 h24 _x41
theorem c11456 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 0 1 := fun t => c518 h h2 t _x9 h3 h4 _x18
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11455 h t _x18 _x14 _x3 _x9 _x2 _x40 _x27 _x29)
  have h8 : ¬ p true 3 6 := fun t => c165 h h1 h6 _x29 t h7 h0
  have h9 : ¬ p false 1 6 := fun t => c574 h h2 _x3 h4 h3 _x9 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c217 h t h1 h0 h7 h10 _x29
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c618 h h2 h13 h3 _x9 t _x18
  have h15 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h16 : ¬ p false 1 5 := fun t => c612 h h2 h13 t _x9 _x16 _x18
  have h17 : ¬ p false 2 6 := fun t => c686 h h2 _x3 _x16 h3 _x14 t
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c1175 h h5 h14 h16 h9 _x2 t h15 h17)
  have h21 : ¬ p true 5 6 := fun t => c417 h h1 h6 h18 t h7 h0
  have h22 : ¬ p true 3 4 := fun t => c161 h h1 h6 _x29 t h7 h19
  have h23 : ¬ p false 0 4 := fun t => c722 h h2 t h3 _x14 h20 _x18
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h23 t)
  have h25 : ¬ p true 2 5 := fun t => c409 h h24 h6 h18 t h19 h7
  have h26 : ¬ p true 2 3 := fun t => c157 h h24 h6 _x29 t h19 h7
  exact c1693 h h11 h26 h22 h8 h12 h25 _x40 h21
theorem c11457 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11454 h t _x9 _x2 _x7 _x40 _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11448 h t _x9 _x2 _x7 _x40 _x27 _x29)
  have h5 : ¬ p false 1 6 := fun t => c574 h h1 h4 h3 h2 _x9 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c518 h h1 t _x9 h2 h3 _x18
  have h12 : ¬ p false 1 3 := fun t => c618 h h1 h10 h2 _x9 t _x18
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c11455 h t _x18 h0 h4 _x9 _x2 _x40 _x27 _x29)
  have h15 : ¬ p false 3 4 := fun t => c11456 h t _x18 h0 h4 _x9 _x2 _x40 _x27 _x29
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c161 h h7 h13 _x29 h16 h14 t
  have h18 : ¬ p true 2 3 := fun t => c189 h h7 h13 h6 h14 h16 t
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : ¬ p false 0 4 := fun t => c700 h t h4 _x18 h19 h0 h2
  have h22 : ¬ p false 4 6 := fun t => c678 h h10 h4 h20 h19 t h2
  exact c1280 h h11 _x7 h12 h5 h21 h8 h15 h22
theorem c11458 (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x41 : ¬ p true 4 6) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 1 5 := fun t => c570 h h1 _x3 h2 t _x9 h3
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c614 h h1 h7 h2 t _x9 h3
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 1 6 := fun t => c574 h h1 _x3 h2 h9 _x9 t
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1175 h t h8 h4 h10 _x2 _x12 h12 _x15)
  have h16 : ¬ p false 5 6 := fun t => c524 h _x3 h15 _x9 h3 t h2
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c297 h h11 t h5 h17 _x39 h0
  have h19 : ¬ p true 1 4 := fun t => c829 h h5 t h13 h0 _x39 h17
  exact c11367 h h17 _x41 h18 h19 h5 _x40 h11 h14 _x27 _x29
theorem c11459 (_x15 : p false 2 6) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c398 h _x6 t _x9 _x19 _x14 _x15
  have h1 : ¬ p false 3 4 := fun t => c686 h _x6 _x3 t _x19 _x14 _x15
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c185 h _x23 h2 _x32 _x39 h3 _x34
theorem c11460 (_x41 : ¬ p true 4 6) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 1 6 := fun t => c574 h h0 _x3 h4 h2 _x9 t
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c11459 h t _x39 _x14 h6 _x3 _x9 h3 h2 h1 h0
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c11458 h h7 t _x41 _x39 _x3 _x9 _x2 _x40 _x27 _x29)
  exact c674 h h0 _x3 h9 _x14 h2 h8
theorem c11461 (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x41 : p true 4 6) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c1582 h _x2 _x7 _x12 h2 _x11 _x18 t _x21)
  have h7 : ¬ p true 1 5 := fun t => c793 h t _x29 h0 h3 _x41 h5
  have h8 : ¬ p false 1 5 := fun t => c570 h h4 _x3 h1 t _x9 h6
  exact c10 h h8 h7
theorem c11462 (_x38 : p true 3 5) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c811 h _x32 _x29 _x38 t _x34 _x41
  have h1 : ¬ p true 5 6 := fun t => c765 h _x29 _x28 _x34 _x41 t _x38
  exact c3799 h _x31 _x40 _x28 _x37 _x36 _x33 _x34 _x29 _x32 _x41 h1 h0
theorem c11463 (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 3 5 := fun t => c11462 h t _x31 _x37 _x33 _x41 _x36 _x32 _x28 _x40 h0 _x29
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1096 h _x22 _x24 _x25 _x27 _x31 t h1 _x40)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c1093 h _x22 _x24 _x25 _x27 _x31 h1 _x40 t)
  exact c803 h _x32 _x29 _x37 h0 h2 h3
theorem c11464 (_x9 : p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11448 h t _x9 _x2 _x7 _x40 _x27 _x29)
  have h7 : ¬ p false 1 6 := fun t => c574 h h5 h6 h3 h2 _x9 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c11454 h t _x9 _x2 _x7 _x40 _x27 _x29)
  have h10 : ¬ p false 3 6 := fun t => c11457 h t _x9 _x2 _x7 _x40 _x27 _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c11459 h t h11 h9 h8 h6 _x9 h0 h2 h4 h5
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c11460 h t h11 h9 h6 _x9 _x2 _x40 _x27 _x29)
  have h15 : ¬ p true 0 3 := fun t => c217 h t h0 h4 h14 h8 _x29
  have h16 : ¬ p true 0 1 := fun t => c165 h h0 t _x29 h11 h14 h4
  have h17 : ¬ p true 0 4 := fun t => c193 h t h0 h1 _x29 h11 h14
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : ¬ p false 2 3 := fun t => c54 h h6 h18 _x9 h2 h9 t
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c11461 h t h19 h14 h10 h7 h6 _x9 _x2 _x7 _x27 _x29)
  have h22 : ¬ p false 3 4 := fun t => c514 h h5 h18 _x9 t h3 h21
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c11463 h t h23 h20 h17 h16 h15 h14 h13 h8 h1 _x40 _x27 _x29)
  have h25 : ¬ p true 3 5 := fun t => c763 h h24 h1 h4 h14 h11 t
  have h26 : ¬ p true 2 5 := fun t => c823 h h24 _x29 h11 h14 h4 t
  have h27 : ¬ p true 5 6 := fun t => c793 h h24 _x29 h20 h4 h14 t
  exact c3819 h h13 h25 h1 h26 h23 h20 h4 _x29 h8 h14 h27
theorem c11465 (_x31 : ¬ p true 1 5) (_x11 : ¬ p false 1 6) (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 3 5 := fun t => c49 h _x24 h4 h2 h1 h3 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c1898 h h11 _x31 h5 _x40 _x27 t _x39 _x41)
  have h15 : ¬ p false 1 3 := fun t => c610 h h10 h12 h13 t _x16 h6
  have h16 : ¬ p true 0 4 := fun t => c233 h t _x24 _x29 h0 h14 h1
  have h17 : ¬ p false 0 4 := fun t => c8937 h _x2 h9 _x11 h15 _x1 t _x14 h10 _x9 h8 h7
  exact c4 h h17 h16
theorem c11466 (_x11 : ¬ p false 1 6) (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c11465 h t _x11 _x39 _x1 _x16 _x41 _x24 _x14 _x9 _x2 _x40 _x27 _x29)
  have h9 : ¬ p true 0 4 := fun t => c113 h t _x24 _x29 h8 h0 h4
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8937 h _x2 h3 _x11 t _x1 h10 _x14 h5 _x9 h2 h1)
  have h12 : ¬ p false 1 5 := fun t => c602 h h5 h10 h1 t h11 _x18
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c1171 h _x1 _x9 h12 _x11 _x2 t h3 _x14)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c1168 h _x1 _x9 h12 _x11 _x2 h3 _x14 t)
  exact c740 h h5 h7 h1 _x16 h13 h14
theorem c11467 (_x31 : ¬ p true 1 5) (_x11 : p false 1 6) (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x16 : p false 3 4) (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c1898 h h1 _x31 _x38 _x40 _x27 t _x39 _x41)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c1899 h h1 _x31 _x38 _x40 _x27 t _x39 _x41)
  have h6 : ¬ p false 0 4 := fun t => c600 h h2 t _x16 _x18 _x11 h3
  have h7 : ¬ p true 0 4 := fun t => c233 h t _x24 _x29 h5 h4 h0
  exact c4 h h6 h7
theorem c11468 (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 3 5 := fun t => c49 h _x24 h3 h1 h0 h2 t
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11466 h t _x39 _x1 _x16 _x41 _x18 _x24 _x14 _x9 _x2 _x40 _x27 _x29)
  have h12 : ¬ p false 1 3 := fun t => c620 h h8 h10 h5 _x16 t h11
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c11467 h t h11 _x39 h4 _x16 _x41 _x18 _x24 _x40 _x27 _x29)
  have h14 : ¬ p true 0 4 := fun t => c113 h t _x24 _x29 h13 h2 h0
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c598 h h8 h15 _x16 h6 t h11
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c1183 h _x1 h12 _x9 h16 _x2 h7 _x14 t)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c1186 h _x1 h12 _x9 h16 _x2 t h7 _x14)
  exact c740 h h8 h10 h5 _x16 h18 h17
theorem c11469 (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 3 5 := fun t => c49 h _x24 h9 h1 h5 h0 t
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c11468 h t _x1 _x16 _x41 _x18 _x24 _x14 _x9 _x2 _x40 _x27 _x29)
  have h12 : ¬ p true 1 6 := fun t => c213 h _x24 h2 h5 h1 t h11
  have h13 : ¬ p true 2 6 := fun t => c169 h _x24 h9 h1 h5 t h11
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c1900 h h7 t h10 _x40 _x27 h12 h13 _x41)
  have h17 : ¬ p false 1 3 := fun t => c620 h h6 h8 h3 _x16 t h14
  have h18 : ¬ p false 2 3 := fun t => c740 h h6 h8 h3 _x16 t h15
  have h19 : ¬ p true 0 4 := fun t => c113 h t _x24 _x29 h16 h0 h5
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c1186 h _x1 h17 _x9 t _x2 h18 h4 _x14)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  exact c600 h h8 h21 _x16 _x18 h14 h20
theorem c11470 (_x16 : p false 3 4) (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c11469 h t _x16 _x41 _x18 _x24 _x14 _x9 _x2 _x40 _x27 _x29)
  have h7 : ¬ p false 1 6 := fun t => c538 h h5 h6 t _x18 _x16 h1
  have h8 : ¬ p false 1 5 := fun t => c530 h h3 h6 t h1 _x16 _x18
  have h9 : ¬ p false 1 3 := fun t => c510 h h5 h6 t _x18 h0 h1
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c1166 h h9 _x9 h8 h7 _x2 t h2 _x14)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c1163 h h9 _x9 h8 h7 _x2 h2 _x14 t)
  exact c740 h h3 h5 h1 _x16 h10 h11
theorem c11471 (_x22 : p true 0 1) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c101 h _x24 _x23 _x35 t _x30 _x37
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 3 5 := fun t => c49 h _x24 _x22 _x30 h1 _x35 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c11439 h t _x41 _x37 _x22 h3 _x24 _x23 _x40 _x27 _x29)
  have h5 : ¬ p true 1 6 := fun t => c11425 h t _x41 h0 _x22 _x37 h3 _x24 _x23 _x40 h1 _x27 h2
  have h6 : ¬ p true 2 6 := fun t => c169 h _x24 _x22 _x30 h1 t h4
  exact c10723 h h0 h3 _x23 h5 _x37 h6 _x41 _x22 _x27 _x29
theorem c11472 (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1898 h h1 _x31 _x38 _x40 _x27 t _x39 _x41)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c1899 h h1 _x31 _x38 _x40 _x27 t _x39 _x41)
  exact c233 h _x25 _x24 _x29 h3 h2 h0
theorem c11473 (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : ¬ p false 3 4 := fun t => c11470 h t _x41 _x18 _x24 _x14 _x9 _x2 _x40 _x27 _x29
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c101 h _x24 h2 h0 t h1 h8
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p true 0 1 := fun t => c11471 h t h8 _x41 _x24 h0 h1 h2 _x40 _x27 _x29
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c528 h t h12 h10 h3 _x18 h6
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c103 h h14 h2 h0 t _x29 h1
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c11472 h t h15 h14 h9 _x41 _x24 _x40 _x27 _x29)
  have h17 : ¬ p true 1 6 := fun t => c213 h _x24 h2 h4 h1 t h16
  have h18 : ¬ p true 2 6 := fun t => c223 h h14 h2 t h16 _x29 h1
  exact c1900 h h5 h9 h15 _x40 _x27 h17 h18 _x41
theorem c11474 (_x16 : p false 3 4) (_x39 : ¬ p true 3 6) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11473 h t _x18 _x24 _x14 _x9 _x2 _x40 _x27 _x29)
  have h3 : ¬ p true 2 6 := fun t => c225 h _x24 h1 t h2 h0 _x29
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 1 6 := fun t => c217 h _x24 h1 h5 h2 t _x29
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c620 h h11 h13 h9 _x16 t h7
  have h15 : ¬ p false 0 1 := fun t => c538 h h13 t h7 _x18 _x16 h9
  have h16 : ¬ p false 2 3 := fun t => c740 h h11 h13 h9 _x16 t h4
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c1186 h h15 h14 _x9 t _x2 h16 h10 _x14)
  have h19 : ¬ p true 3 5 := fun t => c49 h _x24 h17 h0 h5 h8 t
  have h20 : ¬ p false 0 4 := fun t => c600 h h13 t _x16 _x18 h7 h18
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c1901 h h12 t h19 _x40 _x27 h6 h3 _x39)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  exact c113 h h22 _x24 _x29 h21 h8 h5
theorem c11475 (_x18 : p false 3 6) (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c11473 h t _x18 _x24 _x14 _x9 _x2 _x40 _x27 _x29)
  have h8 : ¬ p true 1 6 := fun t => c217 h _x24 h2 h5 h7 t _x29
  have h9 : ¬ p true 3 6 := fun t => c197 h _x24 h2 _x28 h1 h7 t
  have h10 : ¬ p true 2 6 := fun t => c225 h _x24 h2 t h7 h1 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h12 : ¬ p false 3 4 := fun t => c11474 h t h9 _x18 _x24 _x14 _x9 _x2 _x40 _x27 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c101 h _x24 h2 h0 t h1 h13
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c1901 h h6 h14 t _x40 _x27 h8 h10 h9)
  have h16 : ¬ p true 0 1 := fun t => c49 h _x24 t h1 h5 h0 h15
  have h17 : ¬ p true 0 4 := fun t => c7536 h h2 t h10 h15 _x40 _x28 h5 _x29 h1
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  exact c540 h h19 h18 h11 _x18 h4 h3
theorem c11476 (_x16 : p false 3 4) (_x41 : ¬ p true 4 6) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 1 6 := fun t => c213 h _x24 h3 h2 h1 t _x39
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c620 h h10 h12 h7 _x16 t h5
  have h14 : ¬ p false 0 1 := fun t => c542 h h12 t h5 h0 _x16 h8
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c49 h _x24 h15 h1 h2 h6 t
  have h17 : ¬ p true 2 6 := fun t => c169 h _x24 h15 h1 h2 t _x39
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c1900 h h11 t h16 _x40 _x27 h4 h17 _x41)
  have h20 : ¬ p false 2 3 := fun t => c740 h h10 h12 h7 _x16 t h18
  have h21 : ¬ p true 0 4 := fun t => c113 h t _x24 _x29 h19 h6 h2
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c1186 h h14 h13 _x9 t _x2 h20 h9 _x14)
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  exact c598 h h10 h23 _x16 h8 h22 h5
theorem c11477 (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p false 3 6 := fun t => c11475 h t h9 _x14 h1 _x2 h4 _x40 _x27 _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c197 h h9 h3 h4 h2 t h11
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c11476 h t h12 h11 h9 _x14 h1 _x2 _x40 _x27 _x29
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c1435 h _x2 _x7 h7 _x14 _x3 t h14 h10)
  have h17 : ¬ p true 0 1 := fun t => c11471 h t h15 h12 h9 h0 h2 h3 _x40 _x27 _x29
  have h18 : ¬ p false 0 1 := fun t => c506 h h8 t h16 h6 h5 h13
  exact c1 h h18 h17
theorem c11478 (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c568 h _x5 _x3 _x16 _x20 t _x10
  have h1 : ¬ p false 1 3 := fun t => c554 h _x6 _x3 t _x10 _x19 _x20
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c1181 h _x1 h1 _x9 h0 _x2 t _x13 _x14)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c1178 h _x1 h1 _x9 h0 _x2 _x13 _x14 t)
  exact c740 h _x6 _x5 _x19 _x16 h2 h3
theorem c11479 (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c1171 h _x1 _x9 _x10 _x11 _x2 t _x13 _x14)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1168 h _x1 _x9 _x10 _x11 _x2 _x13 _x14 t)
  exact c740 h _x6 _x5 _x19 _x16 h0 h1
theorem c11480 (_x1 : ¬ p false 0 1) (_x16 : p false 3 4) (_x5 : p false 0 5) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11478 h t _x1 _x16 _x20 _x3 _x14 _x9 _x2 _x19 _x13 _x6 _x5
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11479 h t h0 _x1 _x16 _x14 _x9 _x2 _x19 _x13 _x6 _x5)
  have h2 : ¬ p false 1 3 := fun t => c558 h _x5 _x3 t h1 _x20 _x19
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c1183 h _x1 h2 _x9 h0 _x2 _x13 _x14 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c1186 h _x1 h2 _x9 h0 _x2 t _x13 _x14)
  exact c678 h _x5 _x3 h4 h3 _x20 _x19
theorem c11481 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11480 h t _x16 _x5 _x20 _x3 _x14 _x9 _x2 _x19 _x13 _x6)
  have h1 : ¬ p false 1 6 := fun t => c538 h _x5 h0 t _x18 _x16 _x19
  have h2 : ¬ p false 1 5 := fun t => c532 h _x3 h0 t _x19 _x20 _x18
  have h3 : ¬ p false 1 3 := fun t => c510 h _x5 h0 t _x18 _x20 _x19
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c1166 h h3 _x9 h2 h1 _x2 t _x13 _x14)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c1163 h h3 _x9 h2 h1 _x2 _x13 _x14 t)
  exact c740 h _x6 _x5 _x19 _x16 h4 h5
theorem c11482 (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c1178 h _x1 _x8 _x9 _x11 _x2 _x13 _x14 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c1181 h _x1 _x8 _x9 _x11 _x2 t _x13 _x14)
  exact c678 h _x5 _x3 h1 h0 _x20 _x19
theorem c11483 (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c11482 h t _x11 _x1 _x20 _x3 _x14 _x9 _x2 _x19 _x13 _x5)
  have h1 : ¬ p false 1 5 := fun t => c554 h _x6 _x3 h0 t _x19 _x20
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c1171 h _x1 _x9 h1 _x11 _x2 t _x13 _x14)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c1168 h _x1 _x9 h1 _x11 _x2 _x13 _x14 t)
  exact c678 h _x5 _x3 h2 h3 _x20 _x19
theorem c11484 (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 1 6 := fun t => c185 h _x23 _x22 t _x39 _x37 h0
  have h2 : ¬ p true 2 6 := fun t => c173 h _x23 _x22 _x30 _x37 _x39 t
  exact c10723 h _x31 _x38 _x23 h1 _x37 h2 _x41 _x22 _x27 _x29
theorem c11485 (_x25 : p true 0 4) (_x22 : p true 0 1) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c53 h _x23 _x22 _x30 _x37 t _x35
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 1 5 := fun t => c99 h _x25 _x23 _x35 t _x29 _x37
  have h3 : ¬ p true 3 6 := fun t => c11484 h t h2 h0 _x22 _x37 _x41 _x30 _x23 _x27 _x29
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c10719 h h2 h0 t _x23 _x37 h3 _x41 _x22 _x27 _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c1898 h h1 h2 h0 _x40 _x27 t h3 _x41)
  exact c219 h _x25 _x23 h5 h4 _x29 _x37
theorem c11486 (_x1 : ¬ p false 0 1) (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 3 4 := fun t => c11481 h t h5 _x18 _x3 _x14 _x9 _x2 h4 h3 h2 h1
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11483 h t _x1 h5 _x3 _x14 _x9 _x2 h4 h3 h2 h1)
  have h14 : ¬ p false 1 3 := fun t => c558 h h1 _x3 t h13 h5 h4
  have h15 : ¬ p true 0 4 := fun t => c11485 h t h12 h7 _x41 h8 h9 h10 _x40 _x27 _x29
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c580 h h16 _x3 _x18 h13 t h4
  have h18 : ¬ p false 2 6 := fun t => c9274 h t _x2 h14 h16 _x9 _x3 h11 h17 h2 _x14 _x1 h4
  exact c1183 h _x1 h14 _x9 h17 _x2 h3 _x14 h18
theorem c11487 (_x41 : ¬ p true 4 6) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c11486 h t _x41 _x18 _x3 _x14 _x9 _x2 _x40 _x27 _x29)
  have h7 : ¬ p false 1 5 := fun t => c532 h _x3 h6 t h0 h5 _x18
  have h8 : ¬ p false 1 6 := fun t => c544 h _x3 h6 t h5 h0 h1
  have h9 : ¬ p false 1 3 := fun t => c510 h h4 h6 t _x18 h5 h0
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c1166 h h9 _x9 h7 h8 _x2 t h2 _x14)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c1163 h h9 _x9 h7 h8 _x2 h2 _x14 t)
  exact c678 h h4 _x3 h10 h11 h5 h0
theorem c11488 (_x12 : ¬ p false 2 3) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c11479 h _x11 t _x1 _x16 _x14 _x9 _x2 _x19 h3 h2 h1)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c1181 h _x1 t _x9 _x11 _x2 _x12 h3 _x14)
  have h9 : ¬ p true 0 4 := fun t => c205 h t h6 h7 _x29 h5 _x41
  have h10 : ¬ p false 0 4 := fun t => c4720 h h2 _x11 _x12 h3 h4 _x7 _x20 _x14 _x19 h8 _x16 t
  exact c4 h h10 h9
theorem c11489 (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11477 h t _x14 _x2 _x7 _x40 _x27 _x29)
  have h7 : ¬ p false 4 6 := fun t => c11483 h _x11 _x1 t h6 _x14 h5 _x2 h4 h3 h2 h1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c11487 h t _x18 h6 _x14 h5 _x2 _x40 _x27 _x29)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 5 6 := fun t => c405 h h9 h12 h11 h8 t h10
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h16 : ¬ p true 3 6 := fun t => c165 h h9 h12 _x29 t h8 h15
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h18 : ¬ p true 0 3 := fun t => c11475 h _x18 t _x14 h5 _x2 h17 _x40 _x27 _x29
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c11479 h _x11 t _x1 _x16 _x14 h5 _x2 h4 h3 h2 h1)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c11488 h t _x16 h7 _x11 _x1 h8 _x14 h5 _x2 _x7 h4 _x27 _x29)
  have h21 : ¬ p false 2 6 := fun t => c740 h h2 h1 h4 _x16 h20 t
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c1178 h _x1 t h5 _x11 _x2 h3 _x14 h21)
  have h24 : ¬ p true 3 4 := fun t => c161 h h9 h12 _x29 t h8 h22
  have h25 : ¬ p false 0 4 := fun t => c594 h h2 t _x16 h23 h19 h14
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  have h27 : ¬ p true 1 5 := fun t => c409 h h26 h12 t h10 h22 h8
  have h28 : ¬ p true 2 3 := fun t => c157 h h26 h12 _x29 t h22 h8
  exact c1694 h h18 h28 h24 h16 h0 h27 _x40 h13
theorem c11490 (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c11477 h t _x14 _x2 _x7 _x40 _x27 _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11487 h t _x18 h1 _x14 h0 _x2 _x40 _x27 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 5 6 := fun t => c405 h h3 h6 h5 h2 t h4
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h15 : ¬ p false 4 6 := fun t => c11483 h _x11 _x1 t h1 _x14 h0 _x2 h9 h10 h11 h13
  have h16 : ¬ p false 3 4 := fun t => c11489 h t _x11 _x1 _x18 _x14 _x2 _x7 _x40 _x27 _x29
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c161 h h3 h6 _x29 h17 h2 t
  have h19 : ¬ p true 2 3 := fun t => c189 h h3 h6 h14 h2 h17 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : ¬ p false 0 4 := fun t => c680 h t h1 h21 h20 h8 h9
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c1280 h _x1 _x7 t _x11 h22 h10 h16 h15)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1275 h _x1 _x7 t _x11 h22 h10 h16 h15)
  exact c372 h h11 h13 h24 h23 h21 h20
theorem c11491 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c566 h _x6 _x3 _x16 _x19 t _x11
  have h1 : ¬ p false 1 3 := fun t => c620 h _x6 _x5 _x19 _x16 t _x11
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c1183 h _x1 h1 _x9 h0 _x2 _x13 _x14 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c1186 h _x1 h1 _x9 h0 _x2 t _x13 _x14)
  exact c740 h _x6 _x5 _x19 _x16 h3 h2
theorem c11492 (_x10 : p false 1 5) (_x15 : p false 2 6) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x11 : p false 1 6) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x18 : p false 3 6) (_x3 : p false 0 3) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c580 h t _x3 _x18 _x11 _x10 h0
  have h4 : ¬ p false 2 3 := fun t => c360 h h2 _x3 t _x15 _x11 _x10
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  exact c10321 h h5 _x38 _x37 _x40 _x23 _x22 _x39 h6 _x35 _x27 _x29
theorem c11493 (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c11477 h t _x14 _x2 _x7 _x40 _x27 _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c11487 h t _x18 h1 _x14 h0 _x2 _x40 _x27 _x29)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 3 6 := fun t => c165 h h5 h13 _x29 t h2 h9
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11490 h t _x1 _x18 _x14 _x2 _x7 _x40 _x27 _x29)
  have h16 : ¬ p false 3 4 := fun t => c11491 h t h15 _x1 h1 _x14 h0 _x2 h6 h8 h10 h12
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c53 h h5 h13 h4 h17 t h3
  have h19 : ¬ p true 2 6 := fun t => c161 h h5 h13 _x29 h17 h2 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c11492 h t h20 h18 h17 h15 h14 h13 _x18 h1 h3 h5 _x40 _x27 _x29
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h23 : ¬ p true 0 4 := fun t => c99 h t h5 h3 h22 _x29 h17
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h25 : ¬ p false 1 3 := fun t => c604 h h10 h24 h6 h7 t h15
  exact c9274 h h20 _x2 h25 h24 h0 h1 h7 h21 h10 _x14 _x1 h6
theorem c11494 (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 1 5 := fun t => c530 h h0 _x1 t _x19 _x16 _x18
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p false 5 6 := fun t => c7441 h _x1 _x16 h6 _x12 _x2 _x14 h1 _x4 _x19 t _x18 h3 _x9
  have h9 : ¬ p true 5 6 := fun t => c793 h h2 _x29 h7 h4 _x41 t
  exact c21 h h8 h9
theorem c11495 (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : ¬ p true 3 5 := fun t => c811 h h2 _x29 t h1 h0 _x41
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 3 6 := fun t => c7060 h _x29 h4 h0 h1 h2 h5 _x28 t _x41
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c530 h h8 _x1 t _x19 _x16 _x18
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c453 h t h4 h1 h12 h2 _x41
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c11494 h t h14 _x16 _x1 _x41 _x18 _x14 _x9 _x2 _x19 _x27 _x29)
  have h16 : ¬ p false 2 6 := fun t => c740 h h8 h10 _x19 _x16 h15 t
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c1163 h t _x9 h11 _x11 _x2 h7 _x14 h16)
  have h19 : ¬ p true 3 4 := fun t => c809 h h12 _x29 t _x41 h17 h1
  have h20 : ¬ p false 5 6 := fun t => c512 h h14 _x1 h18 _x18 t _x19
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 2 3 := fun t => c793 h h12 _x29 t h0 _x41 h21
  have h23 : ¬ p true 0 1 := fun t => c417 h h4 t h12 h21 _x41 h0
  exact c3352 h h23 h22 h6 h12 h5 h19 _x41 h21 h3 h17 h1 _x28
theorem c11496 (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 3 5 := fun t => c811 h _x32 _x29 t _x35 h0 _x41
  have h2 : ¬ p true 1 5 := fun t => c851 h _x32 t _x35 _x33 _x37 _x41
  have h3 : ¬ p true 0 4 := fun t => c205 h t _x23 _x33 _x29 _x32 _x41
  have h4 : ¬ p true 0 1 := fun t => c189 h _x23 t _x32 _x41 _x37 _x33
  exact c1093 h h4 _x24 h3 _x27 h2 h1 _x40 _x42
theorem c11497 (_x36 : p true 2 6) (_x42 : ¬ p true 5 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c811 h _x32 _x29 t _x35 _x34 _x41
  have h1 : ¬ p true 1 5 := fun t => c809 h t _x29 _x37 _x41 _x36 _x35
  have h2 : ¬ p true 0 1 := fun t => c161 h _x23 t _x29 _x37 _x41 _x36
  have h3 : ¬ p true 0 4 := fun t => c219 h t _x23 _x36 _x32 _x29 _x37
  exact c3111 h h2 h3 _x32 _x42 _x30 h0 _x37 _x36 h1 _x34 _x40 _x41 _x29
theorem c11498 (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11493 h t _x18 _x14 _x2 _x7 _x40 _x27 _x29)
  have h1 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11477 h t _x14 _x2 _x7 _x40 _x27 _x29)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c11487 h t _x18 h2 _x14 h1 _x2 _x40 _x27 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 3 := fun t => c11475 h _x18 t _x14 h1 _x2 h4 _x40 _x27 _x29
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h17 : ¬ p false 3 4 := fun t => c11495 h t _x11 h0 h3 _x18 _x14 h1 _x2 h4 h9 _x27 _x29
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c777 h _x29 h4 h6 t h3 h18
  have h20 : ¬ p true 2 3 := fun t => c11496 h t h19 h18 h16 h3 h5 h6 h8 _x40 _x27 _x29
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p true 2 6 := fun t => c11497 h t h19 h18 h16 h3 h6 h7 h8 _x40 h12 _x29
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h24 : ¬ p false 1 5 := fun t => c290 h h13 h0 t h10 h21 h23
  have h25 : ¬ p false 0 4 := fun t => c724 h h13 t h9 h10 h21 h23
  have h26 : ¬ p false 4 6 := fun t => c678 h h15 h2 h21 h23 t h9
  have h27 : ¬ p false 1 3 := fun t => c10941 h t h18 h10 h0 h21 h23 _x27 _x29
  exact c1265 h _x7 h27 h24 _x11 h25 h11 h17 h26
theorem c11499 (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c11477 h t _x14 _x2 _x7 _x40 _x27 _x29)
  have h1 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c11493 h t _x18 _x14 _x2 _x7 _x40 _x27 _x29)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11498 h t _x18 _x14 _x2 _x7 _x40 _x27 _x29)
  have h8 : ¬ p false 4 6 := fun t => c544 h h0 h6 h7 t h2 h3
  have h9 : ¬ p false 3 4 := fun t => c538 h h5 h6 h7 _x18 t h2
  have h10 : ¬ p false 0 4 := fun t => c540 h t h6 h7 _x18 h3 h2
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c10335 h h2 h7 h9 h0 _x2 h6 h3 h1 _x18 _x7 t _x14)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c1475 h _x2 _x7 _x14 t h10 h1 h9 h8)
  exact c298 h h5 h6 h7 h12 h11 h3
theorem c11500 (_x1 : ¬ p false 0 1) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 4 6 := fun t => c165 h h2 h10 _x29 _x39 t h6
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c11480 h _x1 t h9 h12 _x3 _x14 _x9 _x2 h3 h5 h7
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11483 h t _x1 h12 _x3 _x14 _x9 _x2 h3 h5 h7 h9)
  have h15 : ¬ p false 1 3 := fun t => c558 h h9 _x3 t h14 h12 h3
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h17 : ¬ p true 0 4 := fun t => c11485 h t h10 h16 h11 h0 h1 h2 _x40 _x27 _x29
  have h18 : ¬ p true 2 6 := fun t => c173 h h2 h10 h1 h16 _x39 t
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : ¬ p false 1 5 := fun t => c572 h h19 _x3 h4 t h14 h12
  exact c9274 h h20 _x2 h15 h19 _x9 _x3 h4 h21 h7 _x14 _x1 h3
theorem c11501 (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c506 h _x6 _x1 t _x17 _x19 _x20
  have h1 : ¬ p false 1 5 := fun t => c526 h _x6 _x1 t _x17 _x16 _x20
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c1166 h h0 _x9 h1 _x11 _x2 t _x13 _x14)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c1163 h h0 _x9 h1 _x11 _x2 _x13 _x14 t)
  exact c740 h _x6 _x5 _x19 _x16 h2 h3
theorem c11502 (_x20 : p false 4 6) (_x1 : p false 0 1) (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t _x20 h3 _x17
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c213 h t h2 _x34 h1 h6 _x39
  have h8 : ¬ p true 3 5 := fun t => c831 h h6 h1 _x34 h0 t _x39
  have h9 : ¬ p false 3 4 := fun t => c11501 h t h5 _x20 _x1 _x14 _x9 _x2 h3 _x17 _x13 h4 _x5
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c185 h h2 t h6 _x39 h10 _x34
  have h12 : ¬ p true 1 5 := fun t => c853 h h6 t h0 _x34 h10 _x39
  have h13 : ¬ p true 0 4 := fun t => c199 h t h2 _x28 h6 _x39 h10
  exact c1093 h h11 h7 h13 _x27 h12 h8 _x40 _x42
theorem c11503 (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c11477 h t _x14 _x2 _x7 _x40 _x27 _x29)
  have h11 : ¬ p false 3 6 := fun t => c11499 h t _x14 _x2 _x7 _x40 _x27 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c825 h h1 _x29 h12 t h9 h6
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c11500 h t h12 h10 _x14 h0 _x2 _x40 _x27 _x29)
  have h15 : ¬ p false 4 6 := fun t => c11502 h t h14 h13 h12 h10 _x14 h0 _x2 h3 _x40 h4 h5 h6 _x27 h8
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c197 h t h2 h3 h1 h16 h12
  have h18 : ¬ p true 0 1 := fun t => c165 h h2 t _x29 h12 h16 h6
  have h19 : ¬ p true 0 4 := fun t => c193 h t h2 h3 _x29 h12 h16
  have h20 : ¬ p true 1 5 := fun t => c823 h t _x29 h12 h16 h6 h9
  have h21 : ¬ p true 3 5 := fun t => c769 h h1 h3 h9 t h12 h16
  exact c1093 h h18 h17 h19 _x27 h20 h21 _x40 h13
theorem c11504 (_x25 : p true 0 4) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 3 6 := fun t => c213 h _x24 _x23 h0 _x30 _x32 t
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 2 6 := fun t => c233 h _x25 _x24 _x29 _x32 t h0
  have h4 : ¬ p true 3 5 := fun t => c7536 h _x23 _x25 h3 t _x40 _x28 h0 _x29 _x30
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c1893 h h2 t h4 _x40 _x27 h3 h1 _x41)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c11472 h h1 h4 _x25 t _x41 _x24 _x40 _x27 _x29)
  exact c121 h _x25 _x24 _x33 h5 h6 _x30
theorem c11505 (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 2 3 := fun t => c730 h h3 h1 _x14 t _x16 h2
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : ¬ p true 0 4 := fun t => c11504 h t h9 h5 _x41 _x24 h6 h7 _x28 _x40 _x27 _x29
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c720 h h1 h11 _x16 _x18 t _x14
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c1180 h _x1 t _x9 _x11 _x2 h4 h8 h12)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c1170 h _x1 _x9 t _x11 _x2 h4 h8 h12)
  exact c608 h h1 h11 h2 _x18 h13 h14
theorem c11506 (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 3 5 := fun t => c49 h _x24 _x22 _x30 h0 _x35 t
  have h3 : ¬ p true 1 5 := fun t => c121 h _x25 _x24 _x33 _x35 t _x30
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c11472 h t h2 _x25 h3 _x41 _x24 _x40 _x27 _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c1900 h h1 h3 h2 _x40 _x27 _x32 t _x41)
  exact c169 h _x24 _x22 _x30 h0 h5 h4
theorem c11507 (_x39 : ¬ p true 3 6) (_x35 : ¬ p true 2 5) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1894 h _x26 _x35 t _x40 _x27 _x32 _x39 _x41)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c1904 h _x26 t _x35 _x40 _x27 _x32 _x39 _x41)
  exact c63 h _x25 _x22 h1 h0 _x33 _x34
theorem c11508 (_x25 : p true 0 4) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 1 6 := fun t => c11504 h _x25 t _x33 _x41 _x24 _x30 _x23 _x28 _x40 _x27 _x29
  have h3 : ¬ p true 2 5 := fun t => c11506 h t h2 _x25 _x33 _x41 _x24 _x22 _x30 _x40 _x27 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c11507 h t h3 h2 _x25 _x33 _x41 _x22 _x40 h0 _x27 h1)
  have h5 : ¬ p true 2 6 := fun t => c169 h _x24 _x22 _x30 h0 t h4
  have h6 : ¬ p true 3 5 := fun t => c11211 h _x25 h4 h2 _x28 _x22 h5 _x33 t _x27 _x29
  exact c1895 h h1 h3 h6 _x40 _x27 h2 h5 _x41
theorem c11509 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c730 h h7 h9 _x14 t _x16 h0
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11505 h t _x16 _x18 _x41 _x24 _x1 _x14 _x9 _x2 _x28 _x40 _x27 _x29)
  have h13 : ¬ p false 1 3 := fun t => c620 h h7 h9 h4 _x16 t h12
  have h14 : ¬ p true 0 4 := fun t => c11508 h t h11 _x41 _x24 h1 h2 h3 _x28 _x40 _x27 _x29
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c598 h h7 h15 _x16 h5 t h12
  have h17 : ¬ p false 2 6 := fun t => c720 h h9 h15 _x16 _x18 t _x14
  exact c1185 h _x1 h13 _x9 h16 _x2 h10 h6 h17
theorem c11510 (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c213 h _x24 _x23 _x34 _x30 _x32 t
  have h1 : ¬ p true 2 6 := fun t => c181 h _x24 _x22 _x32 t _x34 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c11438 h _x35 h0 _x41 _x37 _x22 t _x24 _x40 _x34 _x27 _x26)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c1903 h _x26 t _x35 _x40 _x27 h1 h0 _x41)
  exact c65 h _x23 _x22 h3 h2 _x37 _x34
theorem c11511 (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1894 h _x26 _x35 t _x40 _x27 _x32 _x39 _x41)
  exact c10981 h h0 _x32 _x30 _x41 _x37 _x23 _x40 _x39 _x22 _x34 _x27 _x26
theorem c11512 (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x26 : ¬ p true 0 5) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 6 := fun t => c11510 h t _x35 _x37 _x41 _x24 _x22 _x30 _x23 _x40 _x34 _x27 _x26
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c11511 h t h0 _x35 _x37 _x41 _x22 _x30 _x23 _x40 _x34 _x27 _x26)
  have h2 : ¬ p true 2 6 := fun t => c169 h _x24 _x22 _x30 _x34 t h1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c1905 h _x26 t _x35 _x40 _x27 h0 h2 _x41)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1895 h _x26 _x35 t _x40 _x27 h0 h2 _x41)
  exact c93 h _x24 _x23 _x34 _x30 h3 h4
theorem c11513 (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 2 5 := fun t => c11471 h _x22 _x37 _x41 _x24 t _x30 _x23 _x40 _x27 _x29
  exact c11512 h h2 _x37 h1 _x41 _x24 _x22 _x30 _x23 _x40 h0 _x27
theorem c11514 (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : ¬ p true 3 4 := fun t => c11513 h t _x41 _x24 h0 h1 h2 _x40 _x27 _x29
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c730 h h5 h7 _x14 t h10 h8
  have h12 : ¬ p false 3 6 := fun t => c11509 h h10 t _x41 _x24 _x1 _x14 _x9 _x2 _x28 _x40 _x27 _x29
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : ¬ p true 0 4 := fun t => c11508 h t h13 _x41 _x24 h0 h1 h2 _x28 _x40 _x27 _x29
  have h16 : ¬ p true 2 6 := fun t => c169 h _x24 h0 h1 h4 t h14
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  exact c718 h h5 h17 h10 h3 _x14 h18
theorem c11515 (_x16 : p false 3 4) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c718 h h4 t _x16 h2 _x14 h0
  have h8 : ¬ p false 2 3 := fun t => c740 h h4 h6 h1 _x16 t h0
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : ¬ p true 3 5 := fun t => c7536 h _x23 h9 _x36 t _x40 _x28 h3 _x29 _x30
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c1896 h h5 t h11 _x40 _x27 _x32 _x36 _x39)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c1901 h h5 t h11 _x40 _x27 _x32 _x36 _x39)
  exact c121 h h9 _x24 h10 h12 h13 _x30
theorem c11516 (_x35 : p true 2 5) (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c49 h _x24 _x22 _x30 _x34 _x35 t
  have h1 : ¬ p true 1 5 := fun t => c61 h _x24 _x22 t _x35 _x34 _x37
  exact c1901 h _x26 h1 h0 _x40 _x27 _x32 _x36 _x39
theorem c11517 (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c11514 h t _x24 _x1 _x14 _x9 _x2 _x28 _x40 _x27 _x29)
  have h6 : ¬ p true 3 6 := fun t => c197 h _x24 h2 _x28 h1 h5 t
  have h7 : ¬ p true 2 6 := fun t => c225 h _x24 h2 t h5 h1 _x29
  have h8 : ¬ p true 1 6 := fun t => c217 h _x24 h2 h3 h5 t _x29
  have h9 : ¬ p false 3 4 := fun t => c11515 h t h8 h7 h6 _x24 _x14 h1 h2 _x28 _x40 _x27 _x29
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c11516 h t h10 h8 h7 h6 _x24 h0 h1 _x40 h3 _x27 h4
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c1896 h h4 h11 t _x40 _x27 h8 h7 h6)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c5148 h h8 h11 _x27 h7 h4 _x40 _x24 t h1 _x28 h2)
  exact c65 h h2 h0 h13 h12 h10 h3
theorem c11519 (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1170 h _x1 _x9 _x10 t _x2 _x12 _x13 _x15)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1185 h _x1 t _x9 _x10 _x2 _x12 _x13 _x15)
  exact c558 h _x5 _x3 h1 h0 _x20 _x19
theorem c11520 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c674 h _x6 _x3 t _x14 _x19 _x20
  have h1 : ¬ p false 2 6 := fun t => c686 h _x6 _x3 _x16 _x19 _x14 t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c11519 h t h1 h0 _x20 _x3 _x1 _x9 _x2 _x19 _x13 _x5)
  have h3 : ¬ p false 1 6 := fun t => c568 h _x5 _x3 _x16 _x20 t h2
  have h4 : ¬ p false 1 3 := fun t => c554 h _x6 _x3 t h2 _x19 _x20
  exact c1180 h _x1 h4 _x9 h3 _x2 h0 _x13 h1
theorem c11521 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c674 h _x6 _x3 t _x14 _x19 _x20
  have h1 : ¬ p false 2 6 := fun t => c700 h _x4 _x3 _x18 t _x14 _x19
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c11519 h t h1 h0 _x20 _x3 _x1 _x9 _x2 _x19 _x13 _x5)
  have h3 : ¬ p false 1 3 := fun t => c554 h _x6 _x3 t h2 _x19 _x20
  exact c7450 h _x3 h3 h2 h1 h0 _x2 _x20 _x4 _x19 _x18 _x13 _x9
theorem c11522 (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p true 0 3 := fun t => c11517 h t _x1 _x14 _x9 _x2 _x28 _x40 _x27 _x29
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : ¬ p false 3 4 := fun t => c11520 h t h7 h6 _x1 _x14 _x9 _x2 h4 h3 h2 h1
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p false 2 3 := fun t => c674 h h2 h6 t _x14 h4 h7
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h17 : ¬ p false 0 4 := fun t => c11521 h t h16 h7 h6 _x1 _x14 _x9 _x2 h4 h3 h2 h1
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c11485 h h18 h12 h9 _x41 t h13 h14 _x40 _x27 _x29
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11511 h _x39 t h19 h9 _x41 h12 h13 h14 _x40 h15 _x27 h0)
  have h21 : ¬ p true 2 6 := fun t => c179 h h18 h12 h20 t h11 h9
  have h22 : ¬ p true 3 5 := fun t => c7536 h h14 h18 h21 t _x40 _x28 h15 _x29 h13
  exact c1893 h h0 h19 h22 _x40 _x27 h21 _x39 _x41
theorem c11523 (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c11517 h t _x1 _x14 _x9 _x2 _x28 _x40 _x27 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : ¬ p false 2 3 := fun t => c674 h h9 h1 t _x14 h5 h12
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p false 3 4 := fun t => c11520 h t h12 h1 _x1 _x14 _x9 _x2 h5 h7 h9 h11
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c11522 h t _x41 _x1 _x14 _x9 _x2 _x28 _x40 _x27 _x29)
  have h18 : ¬ p true 1 6 := fun t => c185 h h4 h2 t h17 h16 h8
  have h19 : ¬ p true 2 6 := fun t => c173 h h4 h2 h3 h16 h17 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c692 h t h1 h6 _x14 h20 h12
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 3 5 := fun t => c11211 h h22 h17 h18 _x28 h2 h19 h14 t _x27 _x29
  have h24 : ¬ p true 2 5 := fun t => c11485 h h22 h2 h16 _x41 t h3 h4 _x40 _x27 _x29
  exact c1895 h h10 h24 h23 _x40 _x27 h18 h19 _x41
theorem c11524 (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 2 6 := fun t => c686 h h0 _x3 _x16 _x19 _x14 t
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : ¬ p true 0 4 := fun t => c157 h t h3 _x29 h9 h2 _x41
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c8577 h _x2 h4 h11 _x19 h3 _x14 _x21 h0 _x3 h6 h9 t _x41 _x29
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1170 h _x1 _x9 h12 t _x2 _x12 h5 h1)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c1185 h _x1 t _x9 h12 _x2 _x12 h5 h1)
  exact c620 h h0 h8 _x19 _x16 h14 h13
theorem c11525 (_x35 : p true 2 5) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : ¬ p false 2 6 := fun t => c686 h h2 h4 _x16 h3 _x14 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c161 h h0 h1 _x29 t _x41 h6
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 3 6 := fun t => c165 h h0 h1 _x29 t _x41 h8
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : ¬ p true 5 6 := fun t => c405 h h0 h1 h11 _x41 t _x35
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c11524 h t h14 _x16 _x41 h4 _x1 _x14 _x9 _x2 h3 _x27 _x29)
  have h16 : ¬ p false 0 4 := fun t => c722 h h2 t h3 _x14 h15 h10
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c157 h h17 h1 _x29 t h6 _x41
  have h19 : ¬ p true 1 5 := fun t => c409 h h17 h1 t _x35 h6 _x41
  exact c1694 h _x24 h18 h7 h9 h12 h19 _x40 h13
theorem c11526 (_x12 : ¬ p false 2 3) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 2 6 := fun t => c686 h h0 _x3 _x16 _x19 _x14 t
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 3 6 := fun t => c165 h h4 h5 _x29 t _x41 h3
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : ¬ p false 5 6 := fun t => c11524 h _x12 t _x16 _x41 _x3 _x1 _x14 _x9 _x2 _x19 _x27 _x29
  have h11 : ¬ p true 0 4 := fun t => c157 h t h5 _x29 h9 h2 _x41
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : ¬ p true 1 5 := fun t => c793 h t _x29 h9 h3 _x41 h12
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c580 h h13 _x3 h7 t h15 _x19
  have h17 : ¬ p false 1 3 := fun t => c602 h h0 h13 _x19 h15 t h7
  exact c1180 h _x1 h17 _x9 h16 _x2 _x12 h8 h1
theorem c11527 (_x16 : p false 3 4) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 6 := fun t => c165 h h1 h2 _x29 t _x41 h0
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : ¬ p false 2 6 := fun t => c686 h h7 h5 _x16 h6 _x14 t
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c161 h h1 h2 _x29 t _x41 h10
  have h12 : ¬ p true 2 5 := fun t => c11525 h t _x16 _x41 _x24 _x1 _x14 _x9 _x2 _x40 _x27 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c11526 h t _x16 _x41 h5 _x1 _x14 _x9 _x2 h6 _x27 _x29)
  have h14 : ¬ p false 0 4 := fun t => c722 h h7 t h6 _x14 h13 h4
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c157 h h15 h2 _x29 t h10 _x41
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c1696 h _x24 h16 h11 h3 h8 t h12 _x40)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c1693 h _x24 h16 h11 h3 h8 h12 _x40 t)
  exact c417 h h1 h2 h17 h18 _x41 h0
theorem c11529 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c358 h _x6 _x3 _x12 _x14 _x10 t
  have h1 : ¬ p false 1 3 := fun t => c350 h _x6 _x3 t _x10 _x14 _x15
  exact c1280 h _x1 _x7 h1 h0 _x4 _x13 _x16 _x20
theorem c11530 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c11503 h t _x2 _x7 _x40 _x27 _x29)
  have h1 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p true 0 3 := fun t => c11517 h t _x1 h0 h1 _x2 h4 _x40 _x27 _x29
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c11523 h t _x1 h0 h1 _x2 h4 _x40 _x27 _x29)
  have h15 : ¬ p true 3 6 := fun t => c165 h h3 h11 _x29 t h14 h7
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c11527 h t h14 h12 _x1 h0 h1 _x2 _x40 _x27 _x29
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c161 h h3 h11 _x29 h18 h14 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c700 h t h13 h16 h20 h0 h5
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 2 3 := fun t => c10744 h h3 h4 h22 h15 h18 h19 h14 h2 h11 t _x27 _x29
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h25 : ¬ p false 4 6 := fun t => c674 h h8 h13 h24 h0 h5 t
  have h26 : ¬ p false 1 5 := fun t => c11529 h t h25 h24 h21 h20 h17 h13 _x1 h0 _x7 h6 h8
  have h27 : p false 1 3 := Classical.byContradiction (fun t => c1285 h _x1 _x7 t h26 h21 h6 h17 h25)
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c1275 h _x1 _x7 h26 t h21 h6 h17 h25)
  exact c376 h h8 h10 h0 h24 h27 h28
theorem c11531 (_x16 : p false 3 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 1 3 := fun t => c506 h h1 _x1 t h0 h2 h3
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c542 h h9 _x1 t h3 _x16 h0
  have h11 : ¬ p false 1 5 := fun t => c526 h h1 _x1 t h0 _x16 h3
  have h12 : ¬ p false 2 3 := fun t => c730 h h1 h9 _x14 t _x16 h3
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c1165 h h4 _x9 h11 h10 _x2 h12 h7 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : ¬ p true 0 4 := fun t => c11504 h t h13 h15 _x41 _x24 h5 h6 _x28 _x40 _x27 _x29
  have h17 : ¬ p false 0 4 := fun t => c718 h h1 t _x16 h0 _x14 h14
  exact c4 h h17 h16
theorem c11532 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 1 6 := fun t => c420 h _x4 _x1 t _x15 _x14 h1
  have h3 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t _x14 _x15 h0
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h6 : ¬ p true 3 6 := fun t => c213 h _x24 _x23 _x34 _x30 h4 t
  have h7 : ¬ p true 2 6 := fun t => c221 h _x24 _x23 t h4 _x30 _x37
  have h8 : ¬ p true 3 5 := fun t => c93 h _x24 _x23 _x34 _x30 h5 t
  have h9 : ¬ p true 2 5 := fun t => c101 h _x24 _x23 t h5 _x30 _x37
  exact c1893 h _x26 h9 h8 _x40 _x27 h7 h6 _x41
theorem c11533 (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 1 3 := fun t => c506 h h1 _x1 t _x17 h2 h3
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p false 2 6 := fun t => c11532 h t _x4 h0 _x41 h5 _x1 _x14 _x30 h6 _x40 _x34 _x27 _x26
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c1430 h _x2 _x7 _x13 h7 _x3 h4 _x16 t)
  have h10 : ¬ p true 1 6 := fun t => c221 h h5 h6 h8 t _x30 h0
  have h11 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t h9 _x17 h2
  exact c11 h h11 h10
theorem c11534 (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 3 5 := fun t => c7536 h _x23 _x25 _x36 t _x40 _x28 h0 _x29 _x30
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c1895 h h1 t h2 _x40 _x27 _x32 _x36 _x41)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c1900 h h1 t h2 _x40 _x27 _x32 _x36 _x41)
  exact c101 h _x24 _x23 h3 h4 _x30 _x37
theorem c11535 (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c101 h _x24 _x23 _x35 t _x30 _x37
  have h1 : ¬ p true 3 5 := fun t => c103 h _x25 _x23 _x35 t _x29 _x30
  exact c11472 h _x39 h1 _x25 h0 _x41 _x24 _x40 _x27 _x29
theorem c11536 (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c11534 h t _x32 _x25 _x37 _x41 _x24 _x30 _x23 _x28 _x40 _x27 _x29)
  have h3 : ¬ p true 3 6 := fun t => c223 h _x25 _x23 h2 t _x29 _x30
  have h4 : ¬ p true 2 5 := fun t => c11535 h t h3 _x25 _x37 _x41 _x24 _x30 _x23 _x40 _x27 _x29
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c1904 h h1 t h4 _x40 _x27 _x32 h3 _x41)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c1894 h h1 h4 t _x40 _x27 _x32 h3 _x41)
  exact c93 h _x24 _x23 h0 _x30 h5 h6
theorem c11537 (_x41 : ¬ p true 4 6) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11530 h t _x2 _x7 _x40 _x27 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11503 h t _x2 _x7 _x40 _x27 _x29)
  have h3 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : ¬ p false 3 4 := fun t => c11531 h t _x41 h0 h1 h2 h3 _x2 h6 _x40 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c11533 h t h11 _x41 _x3 h1 h2 h4 _x2 _x7 _x40 h7 h8 h9 _x27 h10
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11536 h t h14 h12 _x41 h0 h4 h5 h6 _x40 _x27 _x29)
  have h16 : ¬ p true 3 6 := fun t => c213 h h0 h5 h9 h4 h15 t
  have h17 : ¬ p true 2 6 := fun t => c233 h h14 h0 _x29 h15 t h9
  have h18 : ¬ p true 2 5 := fun t => c11535 h t h16 h14 h12 _x41 h0 h4 h5 _x40 _x27 _x29
  have h19 : ¬ p true 3 5 := fun t => c7536 h h5 h14 h17 t _x40 h6 h9 _x29 h4
  exact c1893 h h10 h18 h19 _x40 _x27 h17 h16 _x41
theorem c11538 (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11530 h t _x2 _x7 _x40 _x27 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c11503 h t _x2 _x7 _x40 _x27 _x29)
  have h2 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c11537 h t _x3 _x2 _x7 _x40 _x27 _x29)
  have h12 : ¬ p true 3 6 := fun t => c197 h h10 h4 h5 h3 h11 t
  have h13 : ¬ p true 2 6 := fun t => c225 h h10 h4 t h11 h3 _x29
  have h14 : ¬ p true 1 6 := fun t => c217 h h10 h4 h8 h11 t _x29
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 3 4 := fun t => c11515 h t h14 h13 h12 h10 h1 h3 h4 h5 _x40 _x27 _x29
  have h18 : ¬ p false 0 4 := fun t => c540 h t h0 h16 h15 h7 h6
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h21 : ¬ p true 3 5 := fun t => c7536 h h4 h20 h13 t _x40 h5 h8 _x29 h3
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c1896 h h9 t h21 _x40 _x27 h14 h13 h12)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c1901 h h9 t h21 _x40 _x27 h14 h13 h12)
  exact c101 h h10 h4 h22 h23 h3 h19
theorem c11539 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c506 h _x6 _x1 t _x17 _x19 _x20
  have h1 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t _x20 _x19 _x17
  have h2 : ¬ p false 2 3 := fun t => c674 h _x6 _x3 t _x14 _x19 _x20
  have h3 : ¬ p false 2 6 := fun t => c686 h _x6 _x3 _x16 _x19 _x14 t
  have h4 : ¬ p false 1 5 := fun t => c526 h _x6 _x1 t _x17 _x16 _x20
  exact c1165 h h0 _x9 h4 h1 _x2 h2 _x13 h3
theorem c11540 (_x24 : p true 0 3) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 2 3 := fun t => c674 h h0 _x3 t _x14 h1 h2
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 3 6 := fun t => c213 h _x24 _x23 h5 _x30 _x32 t
  have h7 : ¬ p true 0 4 := fun t => c11504 h t _x32 h4 _x41 _x24 _x30 _x23 _x28 _x40 _x27 _x29
  have h8 : ¬ p true 2 6 := fun t => c221 h _x24 _x23 t _x32 _x30 _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  exact c700 h h10 _x3 h9 h11 _x14 h1
theorem c11541 (_x35 : p true 2 5) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 1 := fun t => c185 h _x23 t _x32 _x39 _x37 h0
  have h2 : ¬ p true 5 6 := fun t => c825 h _x30 _x29 _x39 t _x35 h0
  have h3 : ¬ p true 1 5 := fun t => c841 h t _x30 _x37 _x39 _x36 _x35
  exact c10448 h _x32 h1 _x25 h3 _x36 _x23 _x40 h2 _x37 _x30 _x35 _x27
theorem c11542 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c3902 h _x22 _x31 _x33 _x37 _x40 _x36 _x39 _x30 t _x32 _x35 _x28)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1094 h _x22 _x24 _x25 _x27 _x31 _x35 _x40 t)
  exact c755 h _x32 _x28 _x34 _x37 h0 h1
theorem c11543 (_x35 : ¬ p true 2 5) (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c11542 h t _x35 _x22 _x39 _x36 _x25 _x24 _x37 _x32 _x33 _x30 _x28 _x40 _x34 _x27)
  have h1 : ¬ p true 3 5 := fun t => c833 h h0 _x30 _x34 _x36 _x39 t
  have h2 : ¬ p true 5 6 := fun t => c757 h h0 _x28 _x34 _x37 _x39 t
  exact c1092 h _x22 _x24 _x25 _x27 _x35 h1 _x40 h2
theorem c11544 (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t h4 h3 h2
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : ¬ p false 3 4 := fun t => c11539 h t h4 _x3 _x1 _x14 _x9 _x2 h3 h2 h8 h7
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c11540 h t h10 h6 _x41 _x3 _x14 h1 h0 _x28 _x40 _x27 _x29
  have h12 : ¬ p false 2 3 := fun t => c674 h h7 _x3 t _x14 h3 h4
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p false 1 3 := fun t => c506 h h7 _x1 t h2 h3 h4
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h17 : ¬ p false 2 6 := fun t => c692 h h16 _x3 h2 _x14 t h4
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1165 h h14 _x9 t h5 _x2 h12 h8 h17)
  have h20 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 h19 h3 h4 t
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c185 h h0 t h6 h21 h10 h15
  have h23 : ¬ p true 2 5 := fun t => c11541 h t h21 h18 _x25 h10 h6 h1 h0 _x40 _x27 _x29
  exact c11543 h h23 h22 _x27 h21 h18 _x25 h11 h10 h6 h13 h1 _x28 _x40 h15
theorem c11545 (_x41 : ¬ p true 4 6) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : ¬ p false 2 3 := fun t => c674 h h6 _x3 t _x14 h2 h8
  have h10 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t h8 h2 h3
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : ¬ p false 3 4 := fun t => c11539 h t h8 _x3 _x1 _x14 _x9 _x2 h2 h3 h4 h6
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c11544 h t _x41 _x3 _x1 _x14 _x9 _x2 _x28 _x40 _x27 _x29)
  have h16 : ¬ p true 3 6 := fun t => c209 h h15 h1 h11 t h12 h0
  have h17 : ¬ p true 2 6 := fun t => c219 h h15 h1 t h12 _x29 h14
  have h18 : ¬ p true 3 5 := fun t => c7536 h h1 h15 h17 t _x40 _x28 h5 _x29 h0
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c1893 h h7 t h18 _x40 _x27 h17 h16 _x41)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c1898 h h7 t h18 _x40 _x27 h17 h16 _x41)
  exact c99 h h15 h1 h19 h20 _x29 h14
theorem c11546 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c538 h h4 _x1 t _x18 _x16 _x19
  have h6 : ¬ p false 1 5 := fun t => c530 h h2 _x1 t _x19 _x16 _x18
  have h7 : ¬ p false 2 3 := fun t => c722 h h2 _x4 _x19 _x14 t _x18
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c1165 h t _x9 h6 h5 _x2 h7 h0 _x15)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : ¬ p true 5 6 := fun t => c793 h h8 _x29 h10 h1 _x41 t
  have h12 : ¬ p false 5 6 := fun t => c512 h _x4 _x1 h9 _x18 t _x19
  exact c21 h h12 h11
theorem c11547 (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x24 : ¬ p true 0 3) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c7057 h _x12 _x9 _x7 _x18 _x6 _x24 t _x16 _x20 _x1
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c1582 h _x2 _x7 _x12 _x13 _x11 _x18 _x20 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c1165 h t _x9 h0 _x11 _x2 _x12 _x13 _x15)
  exact c502 h _x6 _x1 h2 _x16 _x19 h1
theorem c11548 (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c36 h _x4 _x1 t _x12 _x14 _x19
  have h1 : ¬ p false 5 6 := fun t => c714 h _x6 _x4 _x16 _x12 _x14 t
  have h2 : ¬ p false 1 5 := fun t => c58 h _x4 _x1 t _x14 _x12 _x16
  exact c1362 h _x7 h0 _x9 h2 _x15 _x18 _x20 h1
theorem c11549 (_x4 : p false 0 4) (_x16 : p false 3 4) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 2 6 := fun t => c686 h h2 _x3 _x16 _x19 _x14 t
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 0 3 := fun t => c225 h t h1 h4 _x41 h0 _x29
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 4 6 := fun t => c11539 h _x16 t _x3 _x1 _x14 _x9 _x2 _x19 h7 h6 h2
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : ¬ p false 3 6 := fun t => c11546 h t _x4 h3 _x16 _x41 _x1 _x14 _x9 _x2 _x19 _x27 _x29
  have h11 : ¬ p false 2 3 := fun t => c11548 h t h10 _x4 h8 h3 _x16 _x1 _x14 _x9 _x7 _x19 h2
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 1 5 := fun t => c7057 h h11 _x9 _x7 h10 h2 h5 t _x16 h8 _x1
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11547 h h11 t h10 h5 h8 h3 _x16 _x1 _x9 _x2 _x7 _x19 h6 h2)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : ¬ p false 5 6 := fun t => c548 h _x3 _x1 h14 t _x19 _x16
  have h17 : ¬ p true 5 6 := fun t => c793 h h15 _x29 h12 h9 _x41 t
  exact c21 h h16 h17
theorem c11550 (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 1 4 := fun t => c11464 h t _x2 _x7 _x40 _x27 _x29
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c11503 h t _x2 _x7 _x40 _x27 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c11530 h t _x2 _x7 _x40 _x27 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11538 h t _x2 _x7 _x40 _x27 _x29)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c11545 h t h4 h3 h2 h1 _x2 h0 _x40 _x27 _x29)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c686 h h9 h4 _x16 h8 h2 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c225 h t h7 h13 h5 h6 _x29
  have h15 : ¬ p false 0 4 := fun t => c11549 h t _x16 h5 h4 h3 h2 h1 _x2 _x7 h8 _x27 _x29
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c193 h h16 h7 h0 _x29 t h5
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c538 h h11 h3 t h18 _x16 h8
  have h20 : ¬ p false 1 5 := fun t => c530 h h9 h3 t h8 _x16 h18
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h23 : ¬ p true 2 3 := fun t => c205 h h16 h7 t _x29 h21 h5
  have h24 : ¬ p true 3 4 := fun t => c219 h h16 h7 h13 h21 _x29 t
  have h25 : ¬ p true 2 5 := fun t => c453 h h16 h7 t h22 h21 h5
  have h26 : ¬ p true 5 6 := fun t => c437 h h16 h7 h0 h22 t h5
  exact c1693 h h14 h23 h24 h17 h10 h25 _x40 h26
theorem c11551 (_x24 : p true 0 3) (_x4 : p false 0 4) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x30 : p true 1 4) (_x23 : p true 0 2) (_x28 : p true 1 2) (_x19 : p false 4 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 3 6 := fun t => c197 h _x24 _x23 _x28 _x30 _x41 t
  have h3 : ¬ p true 1 6 := fun t => c217 h _x24 _x23 h1 _x41 t _x29
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  exact c540 h _x4 _x1 h5 h4 h0 _x19
end A5.SevenCert
