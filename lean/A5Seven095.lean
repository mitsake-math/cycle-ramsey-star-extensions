import A5Seven094
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c20513 (_x33 : p true 2 3) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x9 : p false 1 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c623 h _x27 _x23 _x33 _x37 t _x42
  have h5 : ¬ p true 2 5 := fun t => c715 h _x27 _x25 _x37 _x33 t _x42
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h7 : ¬ p false 1 6 := fun t => c578 h h0 _x3 h3 t _x9 h6
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c189 h _x23 t h8 _x41 _x37 _x33
  exact c18875 h _x27 _x37 h9 h4 _x26 h1 _x33 _x25 h8 h5 _x38 _x23
theorem c20514 (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 4 := fun t => c455 h _x27 _x23 _x35 _x40 t _x32
  have h2 : ¬ p true 1 2 := fun t => c485 h _x27 _x25 _x40 _x35 t _x32
  exact c1259 h _x22 h2 h1 h0 _x24 _x33 _x38 _x39
theorem c20515 (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x21 : ¬ p false 5 6) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : ¬ p true 1 6 := fun t => c20514 h t _x22 _x35 h2 _x33 _x27 _x38 _x24 _x25 _x23 h5
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c1244 h _x22 t h0 h6 _x24 _x33 _x38 h5)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c1249 h _x22 t h0 h6 _x24 _x33 _x38 h5)
  exact c15101 h _x21 _x19 _x13 h1 h3 _x27 h7 _x37 h4 h8
theorem c20516 (_x26 : ¬ p true 0 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 3 := fun t => c20510 h t _x17 _x1 _x23 _x37
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c20478 h t _x17 _x1 _x23 _x37
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h11 : ¬ p false 2 6 := fun t => c18908 h h9 t _x17 h10 _x1
  have h12 : ¬ p false 4 6 := fun t => c522 h h10 _x1 h5 t h9 _x17
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p false 5 6 := fun t => c20511 h t h12 h11 h10 h2 h3 h5 _x1 h7 h9
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c667 h h4 _x23 h13 h16 t _x37
  have h18 : ¬ p false 0 6 := fun t => c20512 h t h10 h3 _x17 h5 _x1 h7 h9
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c20513 h t h19 h17 h16 h14 _x26 h2 h4 h5 _x23 _x37
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c18919 h h5 h21 h2 h10 t
  have h23 : ¬ p false 2 4 := fun t => c46 h h10 _x1 h5 t h21 _x17
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h25 : ¬ p false 2 5 := fun t => c19617 h h11 h21 h18 h3 t h10 h22 h7 h2 _x1 h5
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h h25 t)
  have h28 : p true 0 1 := Classical.byContradiction (fun t => c20515 h t h27 h23 h22 h20 h19 h17 h15 h1 h4 _x23 _x37)
  have h29 : ¬ p true 1 4 := fun t => c405 h _x23 h28 t h14 h16 h27
  have h30 : ¬ p true 1 6 := fun t => c12359 h t h0 _x23 _x26 h24 h26 h1 _x37 h28 h14 h6
  have h31 : ¬ p true 1 2 := fun t => c383 h h19 h28 t h26 h24 h16
  exact c17201 h h17 h8 h31 h16 h0 h29 h30 h27 h24 _x23 h13 h19 h4
theorem c20517 (_x22 : p true 0 1) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x24 : ¬ p true 0 3) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p true 1 4 := fun t => c401 h _x23 _x22 t _x40 _x42 _x36
  have h3 : ¬ p true 1 2 := fun t => c391 h _x26 _x22 t _x36 _x41 _x40
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1239 h h3 h2 h0 t _x24 _x33 _x38 _x39)
  have h5 : ¬ p true 2 4 := fun t => c419 h _x26 _x22 h4 _x36 t _x40
  have h6 : ¬ p true 2 5 := fun t => c425 h _x23 _x22 h4 _x41 _x40 t
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  exact c48 h h1 _x1 _x9 h7 h8 _x17
theorem c20518 (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x24 : ¬ p true 0 3) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 4 := fun t => c459 h _x26 _x23 _x36 _x32 t _x40
  have h2 : ¬ p true 1 2 := fun t => c439 h _x26 _x23 t _x32 _x41 _x40
  exact c1259 h _x22 h2 h1 h0 _x24 _x33 _x38 _x39
theorem c20519 (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x24 : ¬ p true 0 3) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 1 := fun t => c20517 h t _x41 _x38 _x36 _x33 _x42 _x40 _x26 _x24 _x17 _x9 _x1 _x23 _x39
  have h2 : ¬ p true 1 6 := fun t => c20518 h t h1 _x41 _x38 _x36 _x33 _x40 _x26 _x24 _x23 _x39
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c1244 h h1 t h0 h2 _x24 _x33 _x38 _x39)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c1249 h h1 t h0 h2 _x24 _x33 _x38 _x39)
  exact c499 h _x27 _x26 _x40 h3 h4 _x36
theorem c20520 (_x36 : p true 2 6) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 2 3 := fun t => c623 h _x27 _x23 t _x37 h2 _x42
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c20516 h t _x17 _x1 _x23 _x37)
  have h6 : ¬ p true 0 3 := fun t => c20510 h t _x17 _x1 _x23 _x37
  have h7 : ¬ p false 0 4 := fun t => c20478 h t _x17 _x1 _x23 _x37
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p true 3 5 := fun t => c667 h h8 _x23 _x36 _x42 t _x37
  have h13 : ¬ p true 4 6 := fun t => c20519 h t h12 _x36 h3 _x42 _x27 h2 h5 h6 _x17 h9 _x1 _x23 h10
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c19021 h h14 t h4 _x17 h9
  have h16 : ¬ p false 2 4 := fun t => c19063 h h0 h14 t h9 h11 h4 _x1
  have h17 : ¬ p false 2 5 := fun t => c19020 h h14 h11 h9 _x17 t
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c20515 h t h19 h16 _x19 h3 _x27 h12 h15 h6 h8 _x23 _x37)
  have h21 : ¬ p true 1 4 := fun t => c399 h _x27 h20 t h2 h19 _x36
  have h22 : ¬ p true 1 6 := fun t => c421 h h8 h20 t _x36 h19 h2
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c17245 h h5 h18 h6 _x42 t h21 h22 h2 h1 h19 _x36 _x27 h8)
  exact c383 h _x27 h20 h23 h18 h2 _x42
theorem c20521 (_x42 : p true 5 6) (_x27 : p true 0 6) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c20516 h t _x17 _x1 _x23 _x37)
  have h4 : ¬ p true 0 3 := fun t => c20510 h t _x17 _x1 _x23 _x37
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c20478 h t _x17 _x1 _x23 _x37
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p true 2 3 := fun t => c623 h _x27 _x23 t _x37 h2 _x42
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p true 2 6 := fun t => c20520 h t _x42 _x27 _x19 _x17 _x1 _x23 _x37
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c832 h h0 h8 t h16 h12 _x17
  have h18 : ¬ p false 5 6 := fun t => c18985 h t h5 _x1 h16 _x17
  have h19 : ¬ p false 2 5 := fun t => c20479 h t h16 _x17 h8 _x1 h10 h12
  have h20 : ¬ p false 4 6 := fun t => c846 h h0 h8 t h16 h14 _x17
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h24 : ¬ p true 3 5 := fun t => c635 h _x27 _x23 h21 _x37 t _x42
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c20515 h t h22 h17 _x19 h13 _x27 h24 h18 h4 h7 _x23 _x37)
  have h26 : ¬ p true 1 4 := fun t => c405 h _x23 h25 t h23 _x42 h22
  have h27 : ¬ p true 1 6 := fun t => c423 h h3 h25 t h23 h21 h22
  have h28 : ¬ p true 1 2 := fun t => c385 h h3 h25 t h21 h23 _x42
  exact c16308 h h13 h3 h24 h26 h4 h1 h27 h21 _x27 h28 h22
theorem c20522 (_x22 : p true 0 1) (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 2 := fun t => c391 h _x26 _x22 t _x36 _x41 _x40
  have h2 : ¬ p true 1 6 := fun t => c419 h _x26 _x22 t _x36 _x34 _x40
  have h3 : ¬ p true 1 4 := fun t => c403 h _x26 _x22 t _x41 _x36 _x35
  exact c1239 h h1 h3 h0 h2 _x24 _x33 _x38 _x39
theorem c20523 (_x27 : p true 0 6) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c20516 h t _x17 _x1 _x23 _x37)
  have h4 : ¬ p true 0 3 := fun t => c20510 h t _x17 _x1 _x23 _x37
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c20478 h t _x17 _x1 _x23 _x37
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c20521 h t _x27 _x19 _x17 _x1 _x23 _x37
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 2 5 := fun t => c18984 h h10 h12 t h5 _x1
  have h14 : ¬ p false 2 6 := fun t => c18985 h h12 h5 _x1 t _x17
  have h15 : ¬ p false 4 6 := fun t => c524 h h5 _x1 h8 t h12 _x17
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : ¬ p true 3 5 := fun t => c719 h _x27 h7 _x37 t h16 h17
  have h20 : ¬ p true 2 3 := fun t => c741 h _x27 h3 h2 _x37 t h17
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c828 h h0 h8 t h21 h10 h12
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h24 : ¬ p true 0 1 := fun t => c20522 h t h23 h20 h19 h18 h17 h16 h2 h3 h4 h9
  have h25 : ¬ p true 1 6 := fun t => c20518 h t h24 h18 h19 h17 h20 h2 h3 h4 _x23 h9
  have h26 : ¬ p true 1 4 := fun t => c20445 h h18 h19 h25 _x27 h3 h16 h17 t _x37
  exact c1244 h h24 h26 h1 h25 h4 h20 h19 h9
theorem c20524 (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x6 : p false 0 6) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x24 : ¬ p true 0 3) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p false 4 6 := fun t => c570 h _x6 h2 _x17 h0 _x9 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 2 6 := fun t => c19016 h h0 _x6 _x17 h2 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p false 2 5 := fun t => c19015 h _x6 h7 t _x17 _x1
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : ¬ p false 5 6 := fun t => c18975 h _x6 t h10 _x17 _x1
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c20517 h t h4 _x38 h6 _x33 h12 _x40 _x26 _x24 _x17 _x9 _x1 _x23 _x39
  have h14 : ¬ p true 1 6 := fun t => c20518 h t h13 h4 _x38 h6 _x33 _x40 _x26 _x24 _x23 _x39
  have h15 : ¬ p true 1 4 := fun t => c20448 h _x33 h13 _x24 _x38 h4 _x6 _x26 h9 _x17 t _x1 _x8 _x23 _x39
  exact c1244 h h13 h15 h1 h14 _x24 _x33 _x38 _x39
theorem c20525 (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c20516 h t _x17 _x1 _x23 _x37)
  have h2 : ¬ p true 0 3 := fun t => c20510 h t _x17 _x1 _x23 _x37
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c20478 h t _x17 _x1 _x23 _x37
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 0 6 := fun t => c20523 h t _x19 _x17 _x1 _x23 _x37
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c19013 h h0 h13 h10 _x17 t
  have h15 : ¬ p false 2 5 := fun t => c19015 h h13 h10 t _x17 _x1
  have h16 : ¬ p false 2 6 := fun t => c19016 h h0 h13 _x17 h3 t
  have h17 : ¬ p false 4 6 := fun t => c570 h h13 h3 _x17 h0 h6 t
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : ¬ p true 3 5 := fun t => c663 h h1 _x23 h18 h19 _x37 t
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c20524 h t h20 h13 h11 h1 h2 _x17 h6 _x1 h8 _x23 h9)
  have h22 : ¬ p true 5 6 := fun t => c717 h h1 h5 _x37 h21 h18 t
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : ¬ p false 3 4 := fun t => c562 h h13 h3 t h6 h0 h23
  have h25 : ¬ p false 2 3 := fun t => c18975 h h13 h23 t _x17 _x1
  exact c1468 h h14 h25 h15 h16 h4 h24 _x19 h17
theorem c20526 (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 _x37 t _x36 _x42
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c532 h h4 _x1 h0 _x19 t h6
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c14884 h h3 _x32 _x22 _x1 h1 _x27 _x19 _x25 _x17 _x42 _x24 t _x37)
  exact c20445 h h8 _x38 _x32 _x27 _x26 _x35 _x36 h9 _x37
theorem c20527 (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 3 := fun t => c717 h _x26 _x25 _x37 t _x36 _x42
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p false 2 4 := fun t => c19026 h _x1 h2 _x19 t _x17
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c20526 h t _x22 _x35 _x38 _x42 _x36 _x27 _x19 _x26 _x24 _x25 _x17 _x1 _x37)
  have h7 : ¬ p true 1 4 := fun t => c473 h _x26 _x25 t h6 _x36 _x35
  have h8 : ¬ p true 1 2 := fun t => c477 h _x26 _x25 h4 t h6 _x42
  exact c1259 h _x22 h8 h7 h0 _x24 h1 _x38 h5
theorem c20528 (_x17 : p false 3 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c20478 h t _x17 _x1 _x23 _x37
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c20510 h t _x17 _x1 _x23 _x37
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c20516 h t _x17 _x1 _x23 _x37)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c20525 h t _x17 _x1 _x23 _x37)
  have h11 : ¬ p false 0 6 := fun t => c518 h t _x1 h2 h10 _x17 h4
  have h12 : ¬ p false 2 6 := fun t => c19022 h h2 h4 t h10 _x17
  have h13 : ¬ p false 5 6 := fun t => c520 h h8 _x1 h2 h10 t h4
  have h14 : ¬ p false 2 4 := fun t => c19026 h _x1 h8 h10 t _x17
  have h15 : ¬ p false 4 6 := fun t => c532 h h8 _x1 h0 h10 t h4
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h21 : ¬ p true 3 5 := fun t => c667 h h6 _x23 h17 h18 t _x37
  have h22 : ¬ p true 2 3 := fun t => c717 h h9 h6 _x37 t h17 h18
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h24 : ¬ p false 2 5 := fun t => c54 h h8 _x1 h2 h10 t h23
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c20527 h t h25 h21 h18 h17 h16 h10 h9 h7 h6 _x17 _x1 _x37)
  have h27 : ¬ p true 1 4 := fun t => c397 h h9 h26 t h19 h17 h18
  have h28 : ¬ p true 1 2 := fun t => c385 h h9 h26 t h19 h20 h18
  have h29 : ¬ p true 1 6 := fun t => c423 h h9 h26 t h20 h19 h25
  exact c1239 h h28 h27 h1 h29 h7 h22 h21 h3
theorem c20529 (_x3 : p false 0 3) (_x27 : p true 0 6) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c520 h _x3 _x1 h3 _x19 t h5
  have h7 : ¬ p false 4 6 := fun t => c532 h _x3 _x1 h0 _x19 t h5
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h10 : ¬ p true 2 3 := fun t => c625 h _x26 _x23 t _x37 h9 h8
  have h11 : ¬ p true 2 4 := fun t => c635 h _x27 _x23 t _x37 h2 h8
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  exact c66 h _x3 _x1 h0 _x19 h13 h12
theorem c20530 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x20 : p false 4 6) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 6 := fun t => c299 h _x26 _x22 t _x36 _x33 _x38
  have h2 : ¬ p true 1 2 := fun t => c263 h _x27 _x22 t _x33 _x38 _x42
  have h3 : ¬ p false 1 6 := fun t => c16280 h _x24 _x40 _x20 _x13 _x27 t h0 h2 _x29 _x36 _x35 _x25 _x22
  exact c11 h h3 h1
theorem c20531 (_x42 : p true 5 6) (_x27 : p true 0 6) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 0 3 := fun t => c20529 h t _x27 _x19 _x26 _x1 _x23 _x37
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 2 4 := fun t => c635 h _x27 _x23 t _x37 h5 _x42
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 2 6 := fun t => c818 h h0 h8 h10 t h12 _x19
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c667 h t _x23 h14 _x42 h5 _x37
  have h16 : ¬ p true 4 6 := fun t => c663 h _x26 _x23 h14 t _x37 h5
  have h17 : ¬ p true 4 5 := fun t => c669 h h3 _x23 h14 _x42 t _x37
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h19 : ¬ p false 2 3 := fun t => c19063 h h0 h18 h12 h6 h10 t _x1
  have h20 : ¬ p false 2 5 := fun t => c822 h h0 h8 h10 h18 h12 t
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h23 : ¬ p true 0 1 := fun t => c20530 h t h22 h21 h18 h17 h15 h14 h12 _x42 h3 _x27 _x26 h5 h7
  have h24 : p true 1 2 := Classical.byContradiction (fun t => c1309 h h23 t h7 h1 h15 h11 h17 h16)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c1294 h h23 h7 h1 t h15 h11 h17 h16)
  exact c381 h _x27 _x26 h5 h21 h24 h25
theorem c20532 (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1402 h _x22 t h1 h0 _x36 h2 _x41 _x42)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c1392 h _x22 h1 t h0 _x36 h2 _x41 _x42)
  exact c75 h _x26 _x23 h3 h4 _x37 _x38
theorem c20533 (_x27 : p true 0 6) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 5 6 := fun t => c20531 h t _x27 _x19 _x26 _x1 _x23 _x37
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c18988 h h7 h9 _x19 t h5
  have h11 : ¬ p false 2 3 := fun t => c18895 h h7 h9 h3 _x19 t
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : ¬ p true 2 6 := fun t => c737 h _x27 _x26 h2 _x37 h12 t
  have h15 : ¬ p true 4 6 := fun t => c735 h _x27 _x26 h2 h13 h12 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : ¬ p false 2 5 := fun t => c820 h h3 h5 h7 h16 t _x19
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c20532 h t h15 h14 h8 _x26 h2 _x23 _x37)
  have h20 : ¬ p true 1 4 := fun t => c53 h _x23 h19 t _x37 h2 h18
  have h21 : ¬ p true 1 2 := fun t => c27 h _x26 h19 t h12 _x37 h2
  exact c1387 h h21 h4 h20 h0 h14 h6 h15 h8
theorem c20534 (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c20532 h t _x41 _x36 _x42 _x26 _x38 _x23 _x37)
  have h4 : ¬ p true 1 4 := fun t => c53 h _x23 h3 t _x37 _x38 _x35
  have h5 : ¬ p true 1 2 := fun t => c27 h _x26 h3 t _x34 _x37 _x38
  exact c1387 h h5 h1 h4 h0 _x36 h2 _x41 _x42
theorem c20535 (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p false 2 4 := fun t => c18988 h h3 h6 _x19 t h5
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h10 : ¬ p false 0 3 := fun t => c520 h t _x1 h9 _x19 h6 h3
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 6 := fun t => c20533 h t _x19 _x26 _x1 _x23 _x37
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c602 h h13 t _x19 h0 h5 h3
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h19 : ¬ p false 2 5 := fun t => c18956 h h18 h3 h5 _x19 t
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c20534 h t h20 _x41 h8 _x42 _x26 h17 _x23 _x37)
  have h22 : ¬ p true 1 4 := fun t => c20407 h h11 h12 h21 h8 h17 t _x1 _x23 _x37
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c1388 h t h4 h22 h1 h12 h2 _x41 _x42)
  have h24 : p true 0 1 := Classical.byContradiction (fun t => c14778 h h21 _x26 h20 h1 h12 t _x42 h15 h11 h22 _x37 h4)
  exact c27 h _x26 h24 h23 h8 _x37 h17
theorem c20536 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : ¬ p true 1 4 := fun t => c53 h _x23 _x22 t _x37 _x38 _x35
  have h4 : ¬ p true 1 2 := fun t => c27 h _x26 _x22 t _x34 _x37 _x38
  exact c1390 h h4 h1 h3 h0 _x27 _x36 h2 _x42
theorem c20537 (_x42 : ¬ p true 5 6) (_x19 : p false 4 5) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 6 := fun t => c20533 h t _x19 _x26 _x1 _x23 _x37
  have h2 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : ¬ p false 0 3 := fun t => c520 h t _x1 h4 _x19 h9 h8
  have h11 : ¬ p false 2 4 := fun t => c18988 h h8 h9 _x19 t h6
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20535 h t _x42 _x19 _x26 _x1 _x23 _x37)
  have h15 : ¬ p true 2 6 := fun t => c663 h _x26 _x23 t h14 _x37 h3
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c820 h h4 h6 h8 h16 t _x19
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c20536 h t h18 h15 h13 _x42 h1 _x26 h3 _x23 _x37
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1395 h h19 h5 t h0 h1 h15 h7 _x42)
  exact c20418 h _x42 h19 h12 h18 h1 h15 h3 h20 h5 _x23 h7
theorem c20538 (_x41 : p true 4 6) (_x15 : p false 2 6) (_x42 : p true 5 6) (_x6 : p false 0 6) (_x19 : p false 4 5) (_x38 : p true 3 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c410 h _x6 _x1 h0 _x19 t _x15
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c820 h _x9 _x8 _x18 _x15 t _x19
  have h4 : ¬ p false 0 4 := fun t => c602 h _x6 t _x19 h0 _x8 _x18
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c530 h _x6 _x1 h0 _x19 t _x18
  have h7 : ¬ p true 0 3 := fun t => c645 h t _x23 h2 _x41 _x42 _x38
  have h8 : ¬ p true 2 3 := fun t => c629 h h5 _x23 t _x38 _x42 _x41
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : ¬ p false 5 6 := fun t => c520 h h9 _x1 _x9 _x19 t _x18
  exact c18782 h h0 _x6 h9 _x18 h3 _x15 h6 h10 h11 _x1 _x8
theorem c20539 (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1406 h _x22 t h1 h0 _x27 _x36 h2 _x41)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c1396 h _x22 h1 t h0 _x27 _x36 h2 _x41)
  exact c75 h _x26 _x23 h3 h4 _x37 _x38
theorem c20540 (_x19 : p false 4 5) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 0 6 := fun t => c20533 h t _x19 _x26 _x1 _x23 _x37
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c602 h h10 t _x19 h0 h6 h8
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c20537 h t _x19 _x26 _x1 _x23 _x37)
  have h14 : ¬ p true 2 6 := fun t => c667 h h12 _x23 t h13 h3 _x37
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c820 h h4 h6 h8 h15 t _x19
  have h17 : ¬ p false 2 4 := fun t => c410 h h10 _x1 h0 _x19 t h15
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : ¬ p true 4 6 := fun t => c20538 h t h15 h13 h10 _x19 h3 h4 _x1 h6 _x23 h8
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c20539 h t h20 h14 h9 _x26 h3 _x23 _x37)
  have h22 : ¬ p true 1 4 := fun t => c53 h _x23 h21 t _x37 h3 h18
  have h23 : ¬ p true 1 2 := fun t => c27 h _x26 h21 t h19 _x37 h3
  exact c1391 h h23 h5 h22 h1 h9 h14 h7 h20
theorem c20541 (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c1391 h t _x29 _x30 h0 _x27 _x36 h1 _x41)
  have h3 : ¬ p true 2 3 := fun t => c23 h _x26 _x22 h2 t _x37 _x40
  have h4 : ¬ p true 2 4 := fun t => c27 h _x26 _x22 h2 t _x37 _x38
  have h5 : ¬ p true 2 5 := fun t => c31 h _x25 _x22 h2 t _x38 _x37
  exact c1187 h _x29 _x30 h0 _x32 h3 h4 h5 _x36
theorem c20542 (_x30 : p true 1 4) (_x22 : p true 0 1) (_x6 : p false 0 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c53 h _x23 _x22 _x30 _x37 h2 t
  have h6 : ¬ p true 2 3 := fun t => c57 h _x23 _x22 _x30 _x40 h2 t
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  exact c286 h _x6 _x1 h0 h7 h8 h4
theorem c20543 (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 4 5 := fun t => c20540 h t _x26 _x1 _x23 _x37
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c20539 h t _x41 _x36 _x27 _x26 h4 _x23 _x37)
  have h11 : ¬ p true 1 4 := fun t => c20542 h t h10 h9 h2 _x1 _x23 _x37
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c1391 h t h6 h11 h0 _x27 _x36 h7 _x41)
  have h13 : ¬ p true 2 3 := fun t => c23 h _x26 h10 h12 t _x37 h2
  have h14 : ¬ p true 2 4 := fun t => c27 h _x26 h10 h12 t _x37 h4
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  exact c166 h h9 _x1 h5 h16 h15 h8
theorem c20544 (_x27 : p true 0 6) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c623 h _x27 _x23 t _x37 _x40 _x42
  have h7 : ¬ p true 2 4 := fun t => c635 h _x27 _x23 t _x37 h2 _x42
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  exact c19063 h h0 _x20 h9 h3 h5 h8 _x1
theorem c20545 (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c20540 h t _x26 _x1 _x23 _x37
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p true 0 6 := fun t => c20544 h t h10 _x42 h2 _x1 _x23 _x37
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c20543 h h11 t _x41 _x26 _x1 _x23 _x37)
  have h14 : ¬ p true 0 4 := fun t => c667 h t _x23 h13 _x42 h4 _x37
  have h15 : ¬ p true 0 3 := fun t => c669 h t _x23 h13 _x42 h2 _x37
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h18 : ¬ p false 0 2 := fun t => c19004 h h10 h9 t h7 h16
  have h19 : ¬ p false 5 6 := fun t => c584 h h16 h17 h9 t h0 h5
  have h20 : ¬ p false 2 4 := fun t => c18965 h h9 h12 h16 h7 t
  have h21 : ¬ p false 0 5 := fun t => c608 h t h16 h10 h9 h7 h0
  have h22 : ¬ p false 2 3 := fun t => c19375 h h16 h9 t h7 h10
  have h23 : ¬ p false 2 6 := fun t => c19009 h h10 h17 t h16 h7
  exact c1518 h h18 h22 h20 h23 h21 h3 h1 h19
theorem c20546 (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x6 : p false 0 6) (_x16 : ¬ p false 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c18782 h h0 _x6 _x3 _x18 _x14 _x15 _x16 _x12 t _x1 _x8)
  exact c18977 h h0 h1 _x6 _x3 _x12
theorem c20547 (_x6 : p false 0 6) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c286 h _x6 _x1 h0 t _x12 h5
  have h7 : ¬ p false 3 4 := fun t => c170 h _x6 _x1 h1 t _x12 _x15
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : ¬ p true 0 3 := fun t => c657 h t _x23 h8 _x42 _x41 _x37
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  exact c20546 h h10 h6 h5 _x1 h3 _x15 _x12 _x6 h7
theorem c20548 (_x42 : p true 5 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20545 h t _x42 _x26 _x1 _x23 _x37)
  have h5 : ¬ p true 2 6 := fun t => c663 h _x26 _x23 t h4 _x37 h2
  have h6 : ¬ p true 2 3 := fun t => c625 h _x26 _x23 t _x37 h4 _x42
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : ¬ p false 0 6 := fun t => c20547 h t h8 h7 h4 _x42 _x1 _x23 _x37
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c635 h h10 _x23 t _x37 h2 _x42
  have h12 : ¬ p true 2 5 := fun t => c647 h h10 _x23 t h2 _x37 h4
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c19867 h h2 _x23 h11 _x26 h4 _x42 h10 h5 t _x37)
  have h14 : ¬ p true 1 6 := fun t => c617 h h10 _x26 h2 _x37 h13 t
  have h15 : ¬ p true 0 1 := fun t => c515 h h10 t h13 _x37 h2 _x42
  exact c1197 h h15 h3 h0 h14 h6 h11 h12 h5
theorem c20549 (_x6 : ¬ p false 0 6) (_x12 : p false 2 3) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h2 : ¬ p true 5 6 := fun t => c20548 h t _x26 _x1 _x23 _x37
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c828 h h0 h1 t _x12 h5 h3
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 3 4 := fun t => c836 h h0 h1 t _x12 h8 h3
  have h10 : ¬ p false 0 2 := fun t => c296 h t _x1 h0 h3 h5 _x12
  have h11 : ¬ p false 0 5 := fun t => c18897 h h5 h3 _x1 _x12 t
  have h12 : ¬ p false 0 3 := fun t => c294 h t _x1 h0 h3 h8 _x12
  have h13 : ¬ p false 4 5 := fun t => c20540 h t _x26 _x1 _x23 _x37
  have h14 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c1012 h h10 h12 h11 _x6 h6 h9 h13 t)
  have h18 : ¬ p false 2 5 := fun t => c848 h h0 h1 h17 h5 _x12 t
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c647 h h16 _x23 h19 h15 _x37 t
  exact c20534 h _x36 h19 h20 h7 h2 _x26 h15 _x23 _x37
theorem c20550 (_x12 : p false 2 3) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 5 6 := fun t => c20548 h t _x26 _x1 _x23 _x37
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h8 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c294 h t _x1 h0 h4 h2 _x12
  have h12 : ¬ p false 2 4 := fun t => c828 h h0 h7 t _x12 h10 h4
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c20549 h t _x12 _x36 _x26 _x1 _x23 _x37)
  have h16 : ¬ p false 2 5 := fun t => c286 h h15 _x1 h0 t _x12 h10
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20534 h _x36 h17 t h14 h3 _x26 h6 _x23 _x37)
  have h19 : ¬ p true 0 6 := fun t => c647 h t _x23 h17 h6 _x37 h18
  have h20 : ¬ p true 0 1 := fun t => c20536 h t h17 _x36 h14 h3 h19 _x26 h6 _x23 _x37
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c1395 h h20 h8 t h1 h19 _x36 h9 h3)
  exact c20418 h h3 h20 h13 h17 h19 _x36 h6 h21 h8 _x23 h9
theorem c20551 (_x22 : ¬ p true 0 1) (_x27 : ¬ p true 0 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c1395 h _x22 h1 t h0 _x27 _x36 h2 _x42)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c1405 h _x22 t h1 h0 _x27 _x36 h2 _x42)
  exact c75 h _x26 _x23 h4 h3 _x37 _x38
theorem c20552 (_x27 : ¬ p true 0 6) (_x6 : p false 0 6) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 2 3 := fun t => c20550 h t _x36 _x26 _x1 _x23 _x37
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 5 6 := fun t => c20548 h t _x26 _x1 _x23 _x37
  have h4 : ¬ p false 4 5 := fun t => c20540 h t _x26 _x1 _x23 _x37
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c20551 h t _x27 _x36 h3 _x26 h7 _x23 _x37)
  have h11 : ¬ p true 1 4 := fun t => c20542 h t h10 _x6 h5 _x1 _x23 _x37
  have h12 : ¬ p true 1 2 := fun t => c23 h _x26 h10 t h2 _x37 h5
  exact c1390 h h12 h8 h11 h0 _x27 _x36 h9 h3
theorem c20553 (_x6 : p false 0 6) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 2 3 := fun t => c20550 h t _x36 _x26 _x1 _x23 _x37
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 5 6 := fun t => c20548 h t _x26 _x1 _x23 _x37
  have h4 : ¬ p false 4 5 := fun t => c20540 h t _x26 _x1 _x23 _x37
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c20552 h t _x6 _x36 _x26 _x1 _x23 _x37)
  have h11 : ¬ p true 4 6 := fun t => c627 h h10 _x23 h2 h7 h5 t
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c20532 h t h11 _x36 h3 _x26 h7 _x23 _x37)
  have h13 : ¬ p true 1 4 := fun t => c20542 h t h12 _x6 h5 _x1 _x23 _x37
  have h14 : ¬ p true 1 2 := fun t => c23 h _x26 h12 t h2 _x37 h5
  exact c1387 h h14 h8 h13 h0 _x36 h9 h11 h3
theorem c20554 (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 5 6 := fun t => c20548 h t _x26 _x1 _x23 _x37
  have h2 : ¬ p false 4 5 := fun t => c20540 h t _x26 _x1 _x23 _x37
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : ¬ p false 2 3 := fun t => c20550 h t _x36 _x26 _x1 _x23 _x37
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p false 0 6 := fun t => c20553 h t _x36 _x26 _x1 _x23 _x37
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c627 h h11 _x23 h9 h5 h3 t
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c20532 h t h12 _x36 h1 _x26 h5 _x23 _x37)
  have h14 : ¬ p true 1 2 := fun t => c23 h _x26 h13 t h9 _x37 h3
  have h15 : ¬ p true 1 4 := fun t => c57 h _x23 h13 t h3 h5 h9
  exact c1387 h h14 h6 h15 h0 _x36 h7 h12 h1
theorem c20555 (_x27 : p true 0 6) (_x36 : p true 2 6) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x9 : p false 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 2 3 := fun t => c741 h _x27 _x26 _x40 _x37 t _x36
  have h4 : ¬ p true 2 4 := fun t => c737 h _x27 _x26 _x38 _x37 t _x36
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  exact c828 h h0 _x9 h6 h5 h2 _x21
theorem c20556 (_x12 : p false 2 3) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h3 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 4 5 := fun t => c20540 h t _x26 _x1 _x23 _x37
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c20548 h t _x26 _x1 _x23 _x37
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c20554 h t _x26 _x1 _x23 _x37)
  have h10 : ¬ p true 0 6 := fun t => c20555 h t h9 h8 h6 _x26 h4 h2 _x37
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p true 4 6 := fun t => c663 h _x26 _x23 h9 t _x37 h4
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h15 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c828 h h0 h2 t _x12 h16 h8
  have h18 : ¬ p false 0 4 := fun t => c19002 h h13 h16 _x12 _x1 t
  have h19 : ¬ p false 2 5 := fun t => c848 h h0 h2 h13 h16 _x12 t
  have h20 : ¬ p false 0 3 := fun t => c18894 h h13 h2 _x12 h11 t
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h25 : ¬ p true 1 4 := fun t => c20407 h h24 h10 h9 h21 h4 t _x1 _x23 _x37
  have h26 : p true 1 2 := Classical.byContradiction (fun t => c1388 h t h14 h25 h1 h10 h15 h12 h7)
  have h27 : p true 0 1 := Classical.byContradiction (fun t => c14778 h h9 _x26 h23 h1 h10 t h7 h22 h24 h25 _x37 h14)
  exact c27 h _x26 h27 h26 h21 _x37 h4
theorem c20557 (_x22 : p true 0 1) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 2 3 := fun t => c20556 h t _x26 _x1 _x23 _x37
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h4 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 4 5 := fun t => c20540 h t _x26 _x1 _x23 _x37
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c20548 h t _x26 _x1 _x23 _x37
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c20554 h t _x26 _x1 _x23 _x37)
  have h11 : ¬ p true 0 6 := fun t => c20555 h t h10 h9 h7 _x26 h5 h3 _x37
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p true 4 6 := fun t => c663 h _x26 _x23 h10 t _x37 h5
  have h14 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h15 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h16 : ¬ p true 1 4 := fun t => c20542 h t _x22 h12 h7 _x1 _x23 _x37
  have h17 : ¬ p true 1 2 := fun t => c23 h _x26 _x22 t h2 _x37 h7
  exact c1388 h h17 h14 h16 h0 h11 h15 h13 h8
theorem c20558 (_x26 : p true 0 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : ¬ p false 4 5 := fun t => c20540 h t _x26 _x1 _x23 _x37
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c20548 h t _x26 _x1 _x23 _x37
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c20554 h t _x26 _x1 _x23 _x37)
  have h11 : ¬ p true 4 6 := fun t => c663 h _x26 _x23 h10 t _x37 h2
  have h12 : ¬ p true 0 6 := fun t => c20555 h t h10 h9 h7 _x26 h2 h3 _x37
  have h13 : ¬ p true 0 1 := fun t => c20557 h t _x26 _x1 _x23 _x37
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c1403 h h13 t h4 h0 h12 h5 h11 h8)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1393 h h13 h4 t h0 h12 h5 h11 h8)
  exact c75 h _x26 _x23 h14 h15 _x37 h2
theorem c20559 (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c1403 h _x22 t _x29 h0 _x27 _x39 _x41 _x42)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c1393 h _x22 _x29 t h0 _x27 _x39 _x41 _x42)
  exact c77 h _x24 _x23 h1 h2 _x40 _x38
theorem c20560 (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p true 0 5 := fun t => c20558 h t _x1 _x23 _x37
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h8 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 4 5 := fun t => c618 h h10 h4 t h7 h9 h6
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h16 : ¬ p false 0 3 := fun t => c582 h h4 t h6 h15 h7 h0
  have h17 : ¬ p false 2 4 := fun t => c18906 h h15 h2 h4 t _x1
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c20559 h t h18 _x41 _x42 h12 _x27 h14 h8 _x23 h5)
  have h21 : ¬ p true 1 4 := fun t => c20542 h t h20 h10 h12 _x1 _x23 _x37
  have h22 : ¬ p true 1 2 := fun t => c29 h h18 h20 t h19 h12 h14
  exact c1388 h h22 h8 h21 h1 _x27 h5 _x41 _x42
theorem c20561 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c588 h _x5 t _x9 _x8 _x18 _x21
  have h2 : ¬ p false 4 6 := fun t => c582 h _x5 _x3 _x18 t _x9 h0
  have h3 : ¬ p false 2 6 := fun t => c18923 h h0 _x18 _x3 _x5 t
  exact c20511 h _x21 h2 h3 _x5 _x3 h1 _x9 _x1 _x8 _x18
theorem c20562 (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 5 := fun t => c20558 h t _x1 _x23 _x37
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 2 5 := fun t => c18915 h h5 h8 t h7 h3
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p false 2 3 := fun t => c18918 h h0 h8 h3 h5 t
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h14 : ¬ p false 4 5 := fun t => c618 h h8 h3 t h13 h7 h5
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h19 : ¬ p false 0 4 := fun t => c588 h h3 t h13 h7 h5 h18
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20560 h t _x42 _x27 _x1 _x23 _x37)
  have h22 : ¬ p false 0 3 := fun t => c20561 h t h18 h3 h13 _x1 h7 h5
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h24 : ¬ p true 2 6 := fun t => c693 h h20 h23 h17 h10 t h21
  have h25 : ¬ p true 1 4 := fun t => c20419 h h3 _x27 h24 h17 t _x1 _x23 _x37
  have h26 : p true 1 2 := Classical.byContradiction (fun t => c1390 h t h6 h25 h1 _x27 h24 h4 _x42)
  have h27 : p true 0 1 := Classical.byContradiction (fun t => c1395 h t h6 h25 h1 _x27 h24 h4 _x42)
  exact c25 h h20 h27 h26 h12 h17 h15
theorem c20563 (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c20562 h t _x27 _x1 _x23 _x37)
  have h2 : ¬ p true 0 5 := fun t => c20558 h t _x1 _x23 _x37
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 2 5 := fun t => c18915 h h5 h8 t h7 h3
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h12 : ¬ p false 4 5 := fun t => c618 h h8 h3 t h11 h7 h5
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c669 h _x24 _x23 t h1 h13 _x37
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p true 1 4 := fun t => c20419 h h3 _x27 h16 h15 t _x1 _x23 _x37
  have h19 : ¬ p false 2 4 := fun t => c492 h h8 h3 h0 h11 t h17
  have h20 : ¬ p true 2 4 := fun t => c20481 h h18 h10 t h1 h13 _x24 _x23 _x37
  exact c13 h h19 h20
theorem c20564 (_x27 : ¬ p true 0 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c20558 h t _x1 _x23 _x37
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 4 5 := fun t => c618 h h10 h2 t h5 h7 h9
  have h12 : ¬ p false 2 3 := fun t => c18918 h h0 h10 h2 h9 t
  have h13 : ¬ p false 2 5 := fun t => c18915 h h9 h10 t h7 h2
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c20562 h t _x27 _x1 _x23 _x37)
  have h18 : ¬ p true 0 3 := fun t => c20563 h t _x27 _x1 _x23 _x37
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c582 h h2 h19 h9 t h5 h0
  have h21 : ¬ p false 2 6 := fun t => c18923 h h0 h9 h19 h2 t
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : ¬ p true 2 4 := fun t => c3002 h h17 h22 h15 h23 h14 t h4 _x37 h16
  have h25 : ¬ p false 2 4 := fun t => c20402 h h19 h10 h23 t h4 _x1 _x23 _x37
  exact c13 h h25 h24
theorem c20565 (_x3 : p false 0 3) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x38 : p true 3 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c582 h _x5 _x3 _x18 t _x9 h0
  have h2 : ¬ p false 4 5 := fun t => c18921 h _x3 _x13 _x8 t _x5
  have h3 : ¬ p false 2 3 := fun t => c118 h _x5 _x3 t _x13 _x9 h0
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  exact c627 h _x27 _x23 h6 _x38 h5 h4
theorem c20566 (_x40 : p true 4 5) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h6 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c20558 h t _x1 _x23 _x37
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c20564 h t _x1 _x23 _x37)
  have h11 : ¬ p true 2 4 := fun t => c635 h h10 _x23 t _x37 h7 _x42
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c20565 h t h12 h10 h9 h7 h5 h4 _x23 h2
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c623 h h10 _x23 t _x37 _x40 _x42
  have h16 : ¬ p true 2 6 := fun t => c669 h h14 _x23 t _x42 _x40 _x37
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : ¬ p false 4 5 := fun t => c34 h h9 _x1 h4 h17 h12 t
  have h20 : ¬ p false 5 6 := fun t => c18897 h h2 t _x1 h17 h9
  have h21 : ¬ p false 0 6 := fun t => c18918 h h0 t h9 h2 h17
  have h22 : ¬ p false 0 4 := fun t => c17446 h h17 h2 t h9 _x23 h4 h18
  have h23 : ¬ p false 2 5 := fun t => c282 h h9 _x1 h4 h2 h18 t
  have h24 : ¬ p false 0 2 := fun t => c342 h h9 t h18 h2 h4 h0
  exact c1062 h h24 h13 h22 h21 h23 h6 h19 h20
theorem c20567 (_x42 : p true 5 6) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c20564 h t _x1 _x23 _x37)
  have h2 : ¬ p true 0 5 := fun t => c20558 h t _x1 _x23 _x37
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 2 4 := fun t => c635 h h1 _x23 t _x37 h5 _x42
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c20565 h t h12 h1 h3 h5 h6 h8 _x23 h10
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c20566 h t _x42 _x1 _x23 _x37
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c618 h t h3 h16 h6 h8 h10
  have h18 : ¬ p false 4 6 := fun t => c510 h h3 _x1 h8 h10 t h16
  have h19 : ¬ p false 2 3 := fun t => c34 h h3 _x1 h8 t h12 h16
  have h20 : ¬ p false 2 6 := fun t => c818 h h0 h8 h10 t h12 h16
  have h21 : ¬ p false 5 6 := fun t => c18988 h h10 t h16 h12 h8
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c1718 h h13 h19 t h4 h17 h20 h18 h21)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h24 : ¬ p false 2 5 := fun t => c38 h h3 _x1 h8 h22 h12 t
  have h25 : ¬ p true 2 5 := fun t => c657 h h14 _x23 t _x42 h23 _x37
  exact c14 h h24 h25
theorem c20568 (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h5 : ¬ p true 0 5 := fun t => c20558 h t _x1 _x23 _x37
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c20567 h t _x1 _x23 _x37
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c20561 h t h8 h6 h4 _x1 h3 h1
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p false 2 3 := fun t => c18897 h h1 h8 _x1 t h6
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c588 h h6 t h4 h3 h1 h8
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c20564 h t _x1 _x23 _x37)
  have h16 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h19 : ¬ p false 4 6 := fun t => c510 h h6 _x1 h3 h1 t h18
  have h20 : ¬ p false 2 4 := fun t => c18988 h h1 h8 h18 t h3
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : ¬ p true 2 5 := fun t => c647 h h15 _x23 t h17 _x37 h21
  have h24 : ¬ p true 2 6 := fun t => c20509 h _x40 h22 h12 h21 h5 t h15 h10 h14 _x23 _x37
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h24)
  exact c820 h h4 h3 h1 h26 h25 h18
theorem c20569 (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1392 h t _x29 _x30 h0 _x36 h1 _x41 _x42)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1387 h t _x29 _x30 h0 _x36 h1 _x41 _x42)
  exact c31 h _x25 h2 h3 _x35 _x38 _x37
theorem c20570 (_x1 : p false 0 1) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c20472 h t _x1 _x23 _x37)
  have h6 : ¬ p false 3 5 := fun t => c20528 h t _x1 _x23 _x37
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c20558 h t _x1 _x23 _x37
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c20564 h t _x1 _x23 _x37)
  have h11 : ¬ p true 5 6 := fun t => c20567 h t _x1 _x23 _x37
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c588 h h9 t h5 h2 h4 h12
  have h14 : ¬ p false 2 3 := fun t => c18897 h h4 h12 _x1 t h9
  have h15 : ¬ p false 0 3 := fun t => c20561 h t h12 h9 h5 _x1 h2 h4
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c20568 h t _x1 _x23 _x37)
  have h20 : ¬ p true 2 6 := fun t => c725 h h10 h16 h19 h7 h17 t
  have h21 : ¬ p true 4 6 := fun t => c627 h h10 _x23 h17 h7 h19 t
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h23 : ¬ p false 2 5 := fun t => c282 h h9 _x1 h2 h4 h22 t
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c20569 h t h24 h21 h20 h16 h11 h7 h1 _x37)
  have h26 : ¬ p true 0 1 := fun t => c53 h _x23 t h25 _x37 h7 h24
  have h27 : ¬ p true 1 2 := fun t => c77 h h18 _x23 t h25 h19 h7
  exact c1402 h h26 h27 h1 h0 h20 h3 h21 h11
theorem c20571 (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h6 : ¬ p false 0 4 := fun t => c17144 h t h4 h5
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 2 6 := fun t => c719 h _x27 h7 _x37 _x38 h2 t
  have h12 : ¬ p true 4 6 := fun t => c647 h _x27 _x23 h2 _x38 _x37 t
  have h13 : ¬ p true 1 2 := fun t => c31 h h7 h8 t h2 _x38 _x37
  have h14 : ¬ p true 1 4 := fun t => c53 h _x23 h8 t _x37 _x38 h2
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c1387 h h13 h3 h14 h0 h11 h9 h12 t)
  have h19 : ¬ p true 2 4 := fun t => c635 h _x27 _x23 t _x37 _x38 h18
  have h20 : ¬ p true 2 3 := fun t => c715 h _x27 h7 _x37 t h2 h18
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : ¬ p false 3 5 := fun t => c832 h h1 h17 h21 h15 h10 t
  have h24 : ¬ p false 4 5 := fun t => c818 h h1 h4 h10 h15 h21 t
  have h25 : ¬ p false 5 6 := fun t => c828 h h1 h17 h21 h22 h10 t
  have h26 : ¬ p false 0 3 := fun t => c17498 h h16 h5 _x14 h25 t h23 h21 h6 _x23 h4 h15 h24
  have h27 : p false 0 6 := Classical.byContradiction (fun t => c17715 h h22 h10 h24 h6 t h21 h16 h26 h25 h17 h23 h4)
  have h28 : p false 0 2 := Classical.byContradiction (fun t => c1082 h h5 t h26 h6 _x14 h23 h24 h25)
  exact c210 h h27 h28 h21 h17 h4 h10
theorem c20572 (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c15241 h _x16 _x12 _x9 _x19 h0 _x13 _x1 t _x15 _x3 _x8)
  have h2 : ¬ p false 0 5 := fun t => c338 h t h1 _x15 _x11 _x8 _x17
  have h3 : ¬ p false 0 6 := fun t => c19013 h h0 t _x18 _x17 h1
  exact c1021 h _x1 _x3 h2 h3 _x9 _x13 _x16 _x19
theorem c20573 (_x11 : p false 1 6) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c20572 h t _x11 _x9 _x16 _x15 _x19 _x12 _x13 _x17 _x1 _x8 _x18)
  have h2 : ¬ p false 0 6 := fun t => c19016 h h0 t _x17 h1 _x15
  have h3 : ¬ p false 0 5 := fun t => c18923 h h0 _x18 h1 t _x15
  have h4 : ¬ p false 0 2 := fun t => c340 h h1 t _x15 _x11 h0 _x17
  exact c1026 h _x1 h4 h3 h2 _x9 _x13 _x16 _x19
theorem c20574 (_x15 : p false 2 6) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c18954 h h0 _x20 t _x18 _x12
  have h2 : ¬ p false 2 4 := fun t => c19014 h h0 _x20 _x18 t _x17
  have h3 : ¬ p false 3 4 := fun t => c19018 h h0 _x20 _x15 _x17 t
  have h4 : ¬ p false 1 4 := fun t => c846 h h0 t _x20 _x15 _x12 _x17
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c455 h _x27 _x23 _x35 _x40 h5 t
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  exact c20573 h h7 h4 _x18 h3 _x15 h1 _x12 h2 _x17 _x1 _x8
theorem c20575 (_x12 : p false 2 3) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 5 := fun t => c20571 h t _x14 _x27 _x23 _x37
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c18954 h h0 _x20 t h9 _x12
  have h11 : ¬ p false 2 6 := fun t => c20574 h t _x12 _x20 h2 h3 _x40 _x27 h4 h7 _x23 h9
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c17367 h h10 h11 t h7 h4)
  have h14 : ¬ p true 0 3 := fun t => c687 h _x27 t _x37 _x40 h3 h12
  have h15 : ¬ p true 1 4 := fun t => c399 h _x27 h5 t _x40 h3 h12
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  exact c570 h h13 h16 h2 h0 h17 _x20
theorem c20576 (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 2 3 := fun t => c20575 h t _x20 _x14 _x40 _x27 _x23 _x37
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 3 5 := fun t => c20571 h t _x14 _x27 _x23 _x37
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c17286 h _x14 _x15 t h8 h5)
  have h11 : ¬ p true 0 5 := fun t => c741 h _x27 t _x40 _x37 h1 h9
  have h12 : ¬ p true 1 4 := fun t => c399 h _x27 h6 t _x40 h4 h9
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  exact c614 h h10 h13 h3 h8 h14 _x20
theorem c20577 (_x36 : p true 2 6) (_x15 : p false 2 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c741 h _x27 t _x40 _x37 _x33 _x36
  have h4 : ¬ p true 0 3 := fun t => c687 h _x27 t _x37 _x40 _x35 _x36
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  exact c18923 h h0 h2 h6 h5 _x15
theorem c20578 (_x24 : p true 0 3) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : ¬ p true 1 2 := fun t => c33 h _x24 h2 t _x35 _x40 _x37
  have h6 : ¬ p true 1 4 := fun t => c55 h _x24 h2 t _x40 _x35 _x33
  exact c1387 h h5 h3 h6 h0 _x36 h4 _x41 _x42
theorem c20579 (_x26 : p true 0 5) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : ¬ p true 1 2 := fun t => c23 h _x26 h2 t _x33 _x37 _x40
  have h6 : ¬ p true 1 4 := fun t => c51 h _x26 h2 t _x37 _x33 _x35
  exact c1387 h h5 h3 h6 h0 _x36 h4 _x41 _x42
theorem c20580 (_x41 : ¬ p true 4 6) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 2 3 := fun t => c20575 h t h4 _x14 _x40 _x27 _x23 _x37
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c623 h _x27 _x23 h6 _x37 _x40 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c20576 h t h4 _x14 _x40 _x27 _x23 _x37)
  have h9 : ¬ p true 2 6 := fun t => c20577 h t h8 h6 h1 _x40 _x27 _x37
  have h10 : ¬ p true 0 3 := fun t => c20578 h t h9 h7 h6 _x41 h1 _x40 _x23 _x37
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p true 0 5 := fun t => c20579 h t h9 h7 h6 _x41 h1 _x40 _x23 _x37
  have h13 : ¬ p false 0 5 := fun t => c18923 h h0 h3 h11 t h8
  exact c5 h h13 h12
theorem c20581 (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20580 h t _x14 _x40 _x27 _x23 _x37)
  have h5 : ¬ p true 1 6 := fun t => c425 h _x23 h2 t h4 _x40 h3
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c17144 h t h8 h1
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c623 h _x27 _x23 _x33 _x37 _x40 t
  have h13 : ¬ p true 0 3 := fun t => c675 h _x27 t _x33 h3 _x40 h4
  have h14 : ¬ p true 0 5 := fun t => c731 h _x27 t h3 _x33 _x37 h4
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h18 : ¬ p false 0 2 := fun t => c18982 h h0 h16 h11 h15 t
  have h19 : ¬ p false 2 6 := fun t => c18923 h h0 h11 h16 h17 t
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p false 4 6 := fun t => c20576 h h19 t _x14 _x40 _x27 _x23 _x37
  have h22 : ¬ p true 1 4 := fun t => c399 h _x27 h2 t _x40 h3 h20
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c17250 h h18 t _x14 h21 h19 _x27 h9 h1)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  exact c578 h h17 h16 h11 h6 h24 h23
theorem c20582 (_x36 : p true 2 6) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x38 : ¬ p true 3 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : ¬ p true 0 3 := fun t => c687 h _x27 t _x37 _x40 _x35 _x36
  have h3 : ¬ p true 1 4 := fun t => c399 h _x27 _x22 t _x40 _x35 _x36
  exact c1239 h _x28 h3 h0 _x32 h2 _x33 _x38 h1
theorem c20583 (_x9 : p false 1 4) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c826 h _x11 _x9 t _x12 _x17 _x21
  have h1 : ¬ p false 4 5 := fun t => c19022 h _x9 _x18 _x15 t _x17
  have h2 : ¬ p false 3 4 := fun t => c18981 h _x21 t _x17 _x15 _x9
  exact c1022 h _x1 _x2 _x5 _x6 h0 h2 h1 _x20
theorem c20584 (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c17052 h _x19 _x17 _x5 t _x20 _x2 h0 _x6 _x18 _x15 _x1)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c1024 h _x1 _x2 _x5 _x6 _x9 t _x19 _x20)
  exact c18979 h _x21 h1 _x11 h2 _x17
theorem c20585 (_x24 : ¬ p true 0 3) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c1239 h _x28 t h0 _x32 _x24 _x33 _x38 _x39)
  have h9 : ¬ p false 0 2 := fun t => c340 h h7 t _x15 h3 h1 h4
  have h10 : ¬ p false 0 6 := fun t => c19016 h h1 t h4 h7 _x15
  have h11 : ¬ p false 0 5 := fun t => c18923 h h1 h6 h7 t _x15
  have h12 : ¬ p true 5 6 := fun t => c405 h _x23 h5 h8 _x41 t _x35
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c20583 h t h13 h11 h10 h9 _x15 _x20 h2 h3 h4 _x1 h6
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c20584 h t h14 h13 h11 h10 h9 _x15 _x20 h3 h4 _x1 h6)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c17279 h h2 t h7 h3 h13 h9 h15 _x35 _x20 h10 _x1)
  exact c18988 h h6 h13 h15 h16 _x8
theorem c20586 (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c340 h _x3 t _x15 _x11 h0 _x17
  have h2 : ¬ p false 0 6 := fun t => c19016 h h0 t _x17 _x3 _x15
  have h3 : ¬ p false 1 4 := fun t => c20583 h t _x21 _x5 h2 h1 _x15 _x20 _x12 _x11 _x17 _x1 _x18
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c20584 h t h3 _x21 _x5 h2 h1 _x15 _x20 _x11 _x17 _x1 _x18)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c17279 h _x12 t _x3 _x11 _x21 h1 h4 _x35 _x20 h2 _x1)
  exact c18988 h _x18 _x21 h4 h5 _x8
theorem c20587 (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c19079 h h0 _x18 _x1 t _x3 _x21 _x12 _x17 _x11
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c19115 h h0 _x18 _x3 _x20 t _x11 _x9 _x17 _x1 h1 _x12)
  have h3 : ¬ p false 2 4 := fun t => c18979 h _x21 h2 _x11 t _x17
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c1034 h _x1 t _x3 _x5 _x9 h3 h1 _x20)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c1019 h _x1 _x3 _x5 t _x9 h3 h1 _x20)
  exact c19013 h h0 h5 _x18 _x17 h4
theorem c20588 (_x5 : ¬ p false 0 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c20586 h t _x5 _x21 _x15 _x20 _x12 _x11 _x17 _x35 _x1 _x8 _x18
  have h2 : ¬ p false 4 5 := fun t => c19079 h h0 _x18 _x1 t h1 _x21 _x12 _x17 _x11
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c20587 h t h1 _x5 _x21 _x20 _x12 _x11 _x17 _x1 _x18)
  have h4 : ¬ p false 2 4 := fun t => c826 h _x11 h3 t _x12 _x17 _x21
  have h5 : ¬ p false 3 4 := fun t => c18981 h _x21 t _x17 _x15 h3
  exact c16465 h _x5 _x12 h2 h5 _x21 h4 h1 _x20 h0 _x8 _x1
theorem c20589 (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 2 4 := fun t => c826 h _x11 _x9 t _x12 _x17 _x21
  have h1 : ¬ p false 3 4 := fun t => c18981 h _x21 t _x17 _x15 _x9
  exact c1027 h _x1 _x2 _x3 _x6 h0 h1 _x19 _x20
theorem c20590 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c20588 h t _x21 _x18 _x15 _x20 _x12 _x11 _x17 _x35 _x1 _x8)
  have h2 : ¬ p false 0 3 := fun t => c18923 h h0 _x18 t h1 _x15
  have h3 : ¬ p false 0 2 := fun t => c342 h h1 t _x15 _x18 _x8 h0
  have h4 : ¬ p false 0 6 := fun t => c18887 h t _x12 _x11 h1 _x17
  have h5 : ¬ p false 4 5 := fun t => c19079 h h0 _x18 _x1 t h2 _x21 _x12 _x17 _x11
  have h6 : ¬ p false 1 4 := fun t => c20589 h t h5 h4 h3 h2 _x21 _x15 _x20 _x12 _x11 _x17 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c19115 h h0 _x18 h2 _x20 t _x11 h6 _x17 _x1 h5 _x12)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c1029 h _x1 h3 h2 h4 h6 t h5 _x20)
  exact c18979 h _x21 h7 _x11 h8 _x17
theorem c20591 (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 3 5 := fun t => c20571 h t _x14 _x27 _x23 _x37
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20580 h t _x14 _x40 _x27 _x23 _x37)
  have h10 : ¬ p true 1 6 := fun t => c425 h _x23 h1 t h9 _x40 h6
  have h11 : ¬ p true 1 2 := fun t => c387 h _x27 h1 t h6 _x40 h9
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : ¬ p true 2 3 := fun t => c20581 h t _x14 _x40 _x27 _x23 _x37
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c20575 h h14 t _x14 _x40 _x27 _x23 _x37
  have h16 : ¬ p true 2 6 := fun t => c20582 h t h13 h11 h10 h7 h6 _x40 _x27 h1 _x37
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c20585 h t h17 h15 h13 h11 h10 h9 h7 h6 h0 h3 _x23 h4)
  have h19 : ¬ p true 5 6 := fun t => c657 h h18 _x23 h6 t h9 _x37
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  exact c20590 h h20 h17 h5 h3 h15 h14 h12 h8 h6 h0
theorem c20592 (_x17 : p false 3 5) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c19112 h h0 _x18 _x14 _x21 _x17 t _x11 _x12)
  have h2 : ¬ p false 1 4 := fun t => c832 h h0 t h1 _x15 _x18 _x17
  have h3 : ¬ p false 4 5 := fun t => c18955 h _x18 h1 t _x11 _x17
  have h4 : ¬ p false 3 4 := fun t => c856 h _x11 h0 _x17 t h1 _x15
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c17312 h _x18 h4 h0 h1 _x12 t _x11 _x17 h3 _x14 _x20 _x1)
  exact c19116 h h0 _x14 _x18 h5 _x12 _x20 h3 h2 _x11 h4 _x21
theorem c20593 (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c19116 h h0 _x14 _x18 _x3 _x12 _x20 _x19 _x9 _x11 t _x21)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c19107 h h0 _x18 _x14 _x21 _x9 _x20 _x11 _x19 _x3 _x12 t)
  exact c852 h _x11 h0 _x14 h2 h1 _x18
theorem c20594 (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c18982 h h0 _x3 _x18 _x21 t
  have h2 : ¬ p false 0 6 := fun t => c18977 h h0 _x21 t _x3 _x12
  have h3 : ¬ p false 0 5 := fun t => c352 h t _x3 _x8 _x11 _x15 _x14
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c20593 h t _x9 _x18 _x20 _x11 _x12 _x3 _x21 _x14)
  have h5 : ¬ p false 2 4 := fun t => c18988 h _x18 _x21 h4 t _x8
  have h6 : ¬ p false 3 4 := fun t => c18953 h h0 _x18 t _x15 h4
  exact c1025 h _x1 h1 h3 h2 _x9 h5 h6 _x20
theorem c20595 (_x3 : p false 0 3) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p false 0 5 := fun t => c352 h t _x3 _x8 _x11 _x15 _x14
  have h3 : ¬ p false 0 6 := fun t => c18977 h h0 _x21 t _x3 _x12
  have h4 : ¬ p false 0 2 := fun t => c18982 h h0 _x3 _x18 _x21 t
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c20594 h t _x3 _x12 _x21 _x11 _x20 _x15 _x14 _x1 _x8 _x18)
  have h6 : ¬ p false 3 4 := fun t => c17364 h t h5 _x11 _x3 _x21 _x23 _x40 _x14 h1
  have h7 : ¬ p false 2 4 := fun t => c828 h h0 h5 t _x12 _x18 _x21
  have h8 : ¬ p false 4 5 := fun t => c18895 h _x18 _x21 h5 t _x12
  exact c1022 h _x1 h4 h2 h3 h7 h6 h8 _x20
theorem c20596 (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c828 h h0 _x9 t _x12 _x18 _x21
  have h2 : ¬ p false 4 5 := fun t => c18895 h _x18 _x21 _x9 t _x12
  have h3 : ¬ p false 3 4 := fun t => c834 h _x11 _x9 t _x12 _x14 _x21
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c16465 h t _x12 h2 h3 _x21 h1 _x3 _x20 h0 _x8 _x1)
  have h5 : ¬ p false 0 2 := fun t => c342 h h4 t _x15 _x18 _x8 h0
  have h6 : ¬ p false 0 6 := fun t => c18918 h h0 t h4 _x18 _x12
  exact c1027 h _x1 h5 _x3 h6 h1 h3 h2 _x20
theorem c20597 (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c16465 h t _x12 _x19 _x16 _x21 _x13 _x3 _x20 h0 _x8 _x1)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c15241 h _x16 _x12 _x9 _x19 h0 _x13 _x1 t _x15 _x3 _x8)
  exact c342 h h1 h2 _x15 _x18 _x8 h0
theorem c20598 (_x5 : p false 0 5) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c342 h _x5 t _x15 _x18 _x8 h0
  have h2 : ¬ p false 0 6 := fun t => c18918 h h0 t _x5 _x18 _x12
  exact c1029 h _x1 h1 _x3 h2 _x9 _x13 _x19 _x20
theorem c20599 (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 4 := fun t => c20596 h t _x3 _x12 _x21 _x11 _x20 _x15 _x14 _x1 _x8 _x18
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c20597 h t _x13 _x19 h1 _x3 _x12 _x21 _x20 _x15 _x1 _x8 _x18)
  have h3 : ¬ p false 0 5 := fun t => c20598 h t _x13 _x19 h1 _x3 _x12 _x20 _x15 _x1 _x8 _x18
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c12241 h h2 t _x11 _x18 h3 _x3 _x14 _x15 h0 _x1 _x20 _x8)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c17562 h h1 _x1 t _x20 _x21 _x11 _x13 _x14 h3 _x8 _x19)
  exact c330 h h5 h4 _x14 h0 _x8 _x18
theorem c20600 (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 4 := fun t => c20596 h t _x3 _x12 _x21 _x11 _x20 _x15 _x14 _x1 _x8 _x18
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c20599 h t _x19 _x3 _x12 _x21 _x11 _x20 _x15 _x14 _x1 _x8 _x18)
  have h4 : ¬ p false 3 4 := fun t => c852 h _x11 h0 _x14 h3 t _x18
  have h5 : ¬ p false 0 2 := fun t => c15196 h h3 _x11 h0 _x21 _x14 _x19 _x1 t _x15 _x3 _x27 h2 _x8
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c16849 h t _x3 h5 _x20 _x18 h1 h4 _x15 _x8 h0 _x1)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c1033 h _x1 h5 _x3 t h1 h4 _x19 _x20)
  exact c18918 h h0 h6 h7 _x18 _x12
theorem c20601 (_x12 : p false 2 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c20595 h t _x12 _x21 _x11 _x20 _x15 _x14 _x40 _x1 _x8 _x23 _x18
  have h2 : ¬ p false 1 4 := fun t => c20596 h t h1 _x12 _x21 _x11 _x20 _x15 _x14 _x1 _x8 _x18
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c20600 h t h1 _x12 _x21 _x11 _x20 _x15 _x14 _x27 _x1 _x8 _x18)
  have h4 : ¬ p false 2 4 := fun t => c18988 h _x18 _x21 h3 t _x8
  have h5 : ¬ p false 3 4 := fun t => c18953 h h0 _x18 t _x15 h3
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c15248 h _x12 h5 h2 h3 h0 h4 _x1 t _x15 h1 _x8)
  have h7 : ¬ p false 0 5 := fun t => c328 h t h6 _x12 _x18 _x11 h0
  have h8 : ¬ p false 0 6 := fun t => c330 h t h6 _x14 h0 _x8 _x18
  exact c1020 h _x1 h1 h7 h8 h2 h4 h5 _x20
theorem c20602 (_x5 : ¬ p false 0 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c1035 h _x1 t _x3 _x5 _x9 _x13 _x16 _x20)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1020 h _x1 _x3 _x5 t _x9 _x13 _x16 _x20)
  exact c334 h h1 h0 _x14 _x17 _x8 _x11
theorem c20603 (_x19 : p false 4 5) (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c18988 h _x18 _x21 _x19 t _x8
  have h2 : ¬ p false 3 4 := fun t => c18953 h h0 _x18 t _x15 _x19
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c20602 h t h2 h1 _x9 _x3 _x17 _x11 _x20 _x14 _x1 _x8)
  have h4 : ¬ p false 0 2 := fun t => c342 h h3 t _x15 _x18 _x8 h0
  have h5 : ¬ p false 0 6 := fun t => c18911 h t _x15 _x8 h3 _x17
  exact c16849 h h5 _x3 h4 _x20 _x18 _x9 h2 _x15 _x8 h0 _x1
theorem c20604 (_x5 : p false 0 5) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c342 h _x5 t _x15 _x18 _x8 h0
  have h2 : ¬ p false 0 6 := fun t => c18911 h t _x15 _x8 _x5 _x17
  exact c17491 h _x3 h1 _x19 _x21 _x14 _x11 _x1 h2 _x17 _x20 _x8 _x15
theorem c20605 (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 4 5 := fun t => c20603 h t _x9 _x3 _x17 _x21 _x11 _x20 _x15 _x14 _x1 _x8 _x18
  have h3 : ¬ p false 0 5 := fun t => c20604 h t h2 _x3 _x17 _x21 _x11 _x20 _x15 _x14 _x1 _x8 _x18
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c17568 h _x21 _x11 h2 _x15 _x8 t _x14 _x17 h3)
  have h5 : ¬ p false 3 4 := fun t => c856 h _x11 h0 _x17 t h4 _x15
  have h6 : ¬ p false 0 2 := fun t => c15196 h h4 _x11 h0 _x21 _x14 h2 _x1 t _x15 _x3 _x27 h1 _x8
  exact c1033 h _x1 h6 _x3 h3 _x9 h5 h2 _x20
theorem c20606 (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c20605 h t _x3 _x17 _x21 _x11 _x20 _x15 _x14 _x27 _x1 _x8 _x18)
  have h2 : ¬ p false 4 5 := fun t => c19022 h h1 _x18 _x15 t _x17
  have h3 : ¬ p false 2 4 := fun t => c832 h h0 h1 t _x15 _x18 _x17
  have h4 : ¬ p false 0 5 := fun t => c20604 h t h2 _x3 _x17 _x21 _x11 _x20 _x15 _x14 _x1 _x8 _x18
  exact c17568 h _x21 _x11 h2 _x15 _x8 h3 _x14 _x17 h4
theorem c20607 (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c19022 h _x9 _x18 _x15 t _x17
  have h2 : ¬ p false 2 4 := fun t => c832 h h0 _x9 t _x15 _x18 _x17
  exact c15125 h _x9 _x6 _x14 _x5 _x11 _x17 _x1 _x15 _x2 h1 h2 _x8
theorem c20608 (_x17 : p false 3 5) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c20606 h t _x17 _x18 _x21 _x11 _x20 _x15 _x14 _x27 _x1 _x8)
  have h2 : ¬ p false 0 5 := fun t => c352 h t h1 _x8 _x11 _x15 _x14
  have h3 : ¬ p false 0 2 := fun t => c340 h h1 t _x15 _x11 h0 _x17
  have h4 : ¬ p false 0 6 := fun t => c19016 h h0 t _x17 h1 _x15
  have h5 : ¬ p false 1 4 := fun t => c20607 h t h4 h3 h2 _x17 _x11 _x15 _x14 _x1 _x8 _x18
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c20584 h t h5 _x21 h2 h4 h3 _x15 _x20 _x11 _x17 _x1 _x18)
  have h7 : ¬ p false 2 4 := fun t => c18988 h _x18 _x21 h6 t _x8
  have h8 : ¬ p false 3 4 := fun t => c18953 h h0 _x18 t _x15 h6
  exact c1025 h _x1 h3 h2 h4 h5 h7 h8 _x20
theorem c20609 (_x21 : p false 5 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x18 : p false 3 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p false 2 3 := fun t => c20601 h t _x21 _x11 _x20 _x15 _x14 _x40 _x27 _x1 _x8 _x23 _x18
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 3 5 := fun t => c627 h _x27 _x23 h2 t _x40 h0
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  exact c20608 h h4 _x21 _x18 _x8 _x11 _x20 _x15 _x14 _x27 _x1
theorem c20610 (_x19 : p false 4 5) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c814 h _x11 _x8 _x17 _x19 t _x15
  have h2 : ¬ p false 3 4 := fun t => c18953 h h0 _x18 t _x15 _x19
  exact c1025 h _x1 _x2 _x5 _x6 _x9 h1 h2 _x20
theorem c20611 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 5 := fun t => c352 h t _x3 _x8 _x11 _x15 _x14
  have h2 : ¬ p false 0 2 := fun t => c340 h _x3 t _x15 _x11 h0 _x17
  have h3 : ¬ p false 0 6 := fun t => c19016 h h0 t _x17 _x3 _x15
  have h4 : ¬ p false 1 4 := fun t => c20607 h t h3 h2 h1 _x17 _x11 _x15 _x14 _x1 _x8 _x18
  have h5 : ¬ p false 4 5 := fun t => c20610 h t h4 h3 h2 h1 _x17 _x11 _x20 _x15 _x1 _x8 _x18
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c17052 h h5 _x17 h1 t _x20 h2 h0 h3 _x18 _x15 _x1)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c1024 h _x1 h2 h1 h3 h4 t h5 _x20)
  exact c852 h _x11 h0 _x14 h7 h6 _x18
theorem c20612 (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c20611 h t _x17 _x11 _x20 _x15 _x14 _x1 _x8 _x18
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c19115 h h0 _x18 h1 _x20 t _x11 _x9 _x17 _x1 _x19 _x12)
  have h3 : ¬ p false 2 4 := fun t => c852 h _x11 h0 _x14 t h2 _x18
  have h4 : ¬ p false 0 5 := fun t => c20598 h t h3 _x19 _x9 h1 _x12 _x20 _x15 _x1 _x8 _x18
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c1019 h _x1 h1 h4 t _x9 h3 _x19 _x20)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c1034 h _x1 t h1 h4 _x9 h3 _x19 _x20)
  exact c19013 h h0 h5 _x18 _x17 h6
theorem c20613 (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c20611 h t _x17 _x11 _x20 _x15 _x14 _x1 _x8 _x18
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c20612 h t _x9 _x17 _x12 _x11 _x20 _x15 _x14 _x1 _x8 _x18)
  have h3 : ¬ p false 2 4 := fun t => c814 h _x11 _x8 _x17 h2 t _x15
  have h4 : ¬ p false 3 4 := fun t => c18953 h h0 _x18 t _x15 h2
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c15248 h _x12 h4 _x9 h2 h0 h3 _x1 t _x15 h1 _x8)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c20602 h t h4 h3 _x9 h1 _x17 _x11 _x20 _x14 _x1 _x8)
  exact c338 h h6 h5 _x15 _x11 _x8 _x17
theorem c20614 (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c342 h _x5 t _x15 _x18 _x8 h0
  have h2 : ¬ p false 0 6 := fun t => c18887 h t _x12 _x11 _x5 _x17
  exact c1027 h _x1 h1 _x3 h2 _x13 _x16 _x19 _x20
theorem c20615 (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x18 : p false 3 6) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 5 := fun t => c20614 h t _x16 _x13 _x19 _x3 _x17 _x12 _x11 _x20 _x15 _x1 _x8 _x18
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c1017 h _x1 _x3 h1 t _x13 _x16 _x19 _x20)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c1032 h _x1 t _x3 h1 _x13 _x16 _x19 _x20)
  exact c19013 h h0 h2 _x18 _x17 h3
theorem c20616 (_x17 : p false 3 5) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c20611 h t _x17 _x11 _x20 _x15 _x14 _x1 _x8 _x18
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c20613 h t _x17 _x12 _x11 _x20 _x15 _x14 _x1 _x8 _x18)
  have h3 : ¬ p false 4 5 := fun t => c19022 h h2 _x18 _x15 t _x17
  have h4 : ¬ p false 2 4 := fun t => c832 h h0 h2 t _x15 _x18 _x17
  have h5 : ¬ p false 3 4 := fun t => c840 h h0 h2 t _x18 _x15 _x14
  exact c20615 h h5 h4 _x18 h3 h1 _x17 _x12 _x11 _x20 _x15 _x1 _x8
theorem c20617 (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c20591 h t _x40 _x27 _x23 _x37)
  have h3 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c20609 h t _x11 _x20 _x15 h2 _x40 _x27 h3 h7 _x23 h9
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c623 h _x27 _x23 t _x37 _x40 h11
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c20616 h t h13 _x11 _x20 _x15 h2 h3 h7 h9
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c647 h _x27 _x23 t h15 _x37 h1
  have h17 : ¬ p true 2 4 := fun t => c635 h _x27 _x23 t _x37 h15 h11
  have h18 : ¬ p true 1 4 := fun t => c515 h _x27 h5 t _x37 h15 h11
  have h19 : ¬ p true 1 6 := fun t => c547 h h4 h5 t h11 h15 _x37
  have h20 : ¬ p true 2 6 := fun t => c667 h h4 _x23 t h11 h15 _x37
  exact c1187 h h6 h18 h0 h19 h12 h17 h16 h20
theorem c20618 (_x38 : p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p true 2 5 := fun t => c425 h _x23 h2 _x32 _x41 _x40 t
  have h4 : ¬ p true 2 3 := fun t => c189 h _x23 h2 _x32 _x41 _x37 t
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : ¬ p true 5 6 := fun t => c547 h h5 h2 _x32 t _x38 _x37
  have h9 : ¬ p true 0 3 := fun t => c545 h t h2 _x32 _x41 _x40 _x38
  have h10 : ¬ p true 0 5 := fun t => c543 h t h2 _x32 _x41 _x37 _x38
  exact c1705 h h9 h6 h4 h7 h10 h0 h3 h8
theorem c20619 (_x9 : p false 1 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c18982 h h0 _x3 _x18 _x21 t
  have h2 : ¬ p false 0 5 := fun t => c18923 h h0 _x18 _x3 t _x15
  have h3 : ¬ p false 0 6 := fun t => c19016 h h0 t _x17 _x3 _x15
  have h4 : ¬ p false 4 5 := fun t => c19022 h _x9 _x18 _x15 t _x17
  have h5 : ¬ p false 3 4 := fun t => c18981 h _x21 t _x17 _x15 _x9
  exact c17054 h h2 h4 h5 _x20 h1 h0 _x32 h3 _x18 _x15 _x1
theorem c20620 (_x19 : ¬ p false 4 5) (_x9 : ¬ p false 1 4) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1023 h _x1 _x2 _x5 _x6 _x9 t _x19 _x20)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c1024 h _x1 _x2 _x5 _x6 _x9 t _x19 _x20)
  exact c18891 h h0 _x18 _x21 h2 h1
theorem c20621 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c19016 h h0 t _x17 _x3 _x15
  have h2 : ¬ p false 0 5 := fun t => c18923 h h0 _x18 _x3 t _x15
  have h3 : ¬ p false 0 2 := fun t => c18982 h h0 _x3 _x18 _x21 t
  have h4 : ¬ p false 1 4 := fun t => c20619 h t _x3 _x21 _x17 _x32 _x20 _x15 _x1 _x18
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c20620 h t h4 h3 h2 h1 _x21 _x20 _x1 _x18)
  have h6 : ¬ p false 2 4 := fun t => c18988 h _x18 _x21 h5 t _x8
  have h7 : ¬ p false 3 4 := fun t => c18953 h h0 _x18 t _x15 h5
  exact c1025 h _x1 h3 h2 h1 h4 h6 h7 _x20
theorem c20622 (_x19 : p false 4 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 4 := fun t => c19022 h t _x18 _x15 _x19 _x17
  have h2 : ¬ p false 2 4 := fun t => c18988 h _x18 _x21 _x19 t _x8
  have h3 : ¬ p false 3 4 := fun t => c18953 h h0 _x18 t _x15 _x19
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c15248 h _x12 h3 h1 _x19 h0 h2 _x1 t _x15 _x3 _x8)
  have h5 : ¬ p false 0 6 := fun t => c19013 h h0 t _x18 _x17 h4
  have h6 : ¬ p false 0 5 := fun t => c18917 h t _x18 h4 _x8 _x21
  exact c1020 h _x1 _x3 h6 h5 h1 h2 h3 _x20
theorem c20623 (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c20622 h t _x3 _x21 _x17 _x12 _x20 _x15 _x1 _x8 _x18
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c20597 h _x16 t h1 _x9 _x3 _x12 _x21 _x20 _x15 _x1 _x8 _x18)
  have h3 : ¬ p false 0 2 := fun t => c15195 h _x18 _x16 h2 h0 _x21 _x14 h1 _x1 t _x15 _x3 _x8
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c16849 h t _x3 h3 _x20 _x18 _x9 _x16 _x15 _x8 h0 _x1)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c1033 h _x1 h3 _x3 t _x9 _x16 h1 _x20)
  exact c18911 h h4 _x15 _x8 h5 _x17
theorem c20624 (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c20622 h t _x3 _x21 _x17 _x12 _x20 _x15 _x1 _x8 _x18
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c20623 h t _x16 _x3 _x21 _x17 _x12 _x20 _x15 _x14 _x1 _x8 _x18)
  have h3 : ¬ p false 2 4 := fun t => c832 h h0 h2 t _x15 _x18 _x17
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c16465 h t _x12 h1 _x16 _x21 h3 _x3 _x20 h0 _x8 _x1)
  have h5 : ¬ p false 0 2 := fun t => c342 h h4 t _x15 _x18 _x8 h0
  have h6 : ¬ p false 0 6 := fun t => c18918 h h0 t h4 _x18 _x12
  exact c1027 h _x1 h5 _x3 h6 h3 _x16 h1 _x20
theorem c20625 (_x21 : p false 5 6) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c20621 h t _x21 _x17 _x32 _x20 _x15 _x1 _x8 _x18
  have h2 : ¬ p false 4 5 := fun t => c20622 h t h1 _x21 _x17 _x12 _x20 _x15 _x1 _x8 _x18
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c20624 h t h1 _x21 _x17 _x12 _x20 _x15 _x14 _x1 _x8 _x18)
  have h4 : ¬ p false 1 4 := fun t => c836 h h0 t h3 _x12 _x15 _x21
  have h5 : ¬ p false 2 4 := fun t => c18891 h h0 _x18 _x21 t h3
  have h6 : ¬ p false 0 5 := fun t => c20598 h t h5 h2 h4 h1 _x12 _x20 _x15 _x1 _x8 _x18
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c1019 h _x1 h1 h6 t h4 h5 h2 _x20)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c1034 h _x1 t h1 h6 h4 h5 h2 _x20)
  exact c19013 h h0 h7 _x18 _x17 h8
theorem c20626 (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c20591 h t _x40 _x27 _x23 _x37)
  have h2 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p false 1 6 := fun t => c20617 h t _x20 _x15 _x40 _x27 _x23 _x37
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c189 h _x23 h4 h11 h9 _x37 t
  have h13 : ¬ p true 2 5 := fun t => c425 h _x23 h4 h11 h9 _x40 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p true 3 5 := fun t => c20618 h t h11 h9 _x40 _x23 _x37
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c20625 h t h16 h14 h11 _x20 _x15 h1 h2 h6 h8
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c429 h _x23 h4 h11 h18 _x40 t
  have h20 : ¬ p true 0 3 := fun t => c549 h t h4 h11 h18 _x40 _x37
  have h21 : ¬ p true 1 2 := fun t => c441 h h3 _x23 t h11 h18 _x40
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c1439 h h21 h19 h13 t h20 h5 h15 h7)
  have h24 : ¬ p false 1 4 := fun t => c832 h h0 t h22 _x15 h8 h16
  have h25 : ¬ p true 1 4 := fun t => c401 h _x23 h4 t _x40 h18 h23
  exact c9 h h24 h25
theorem c20627 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c19016 h h0 t _x17 _x3 _x15
  have h2 : ¬ p false 0 5 := fun t => c18923 h h0 _x18 _x3 t _x15
  have h3 : ¬ p false 0 2 := fun t => c18982 h h0 _x3 _x18 _x21 t
  exact c1026 h _x1 h3 h2 h1 _x9 _x13 _x16 _x19
theorem c20628 (_x32 : p true 1 6) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c20591 h t _x40 _x27 _x23 _x37)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20626 h t _x15 _x40 _x27 _x23 _x37)
  have h5 : ¬ p false 1 4 := fun t => c19020 h h4 h3 t _x17 h1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c822 h h0 h8 h3 h4 t h1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c808 h h0 h8 t h4 _x15 h1
  have h12 : ¬ p false 4 5 := fun t => c18956 h h4 h3 h8 t h1
  have h13 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c429 h _x23 h14 _x32 t _x40 h10
  have h16 : ¬ p true 2 3 := fun t => c207 h _x27 _x23 t _x37 h6 _x32
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p false 0 3 := fun t => c20627 h t h17 h5 _x17 h11 h9 h12 _x15 h13 h3
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c15392 h h18 h17 h5 t h11 h19 h0 h13 h12 _x15 h4 h8)
  have h21 : ¬ p false 0 6 := fun t => c19013 h h0 t h3 _x17 h20
  have h22 : ¬ p false 0 5 := fun t => c18917 h t h3 h20 h8 h17
  exact c1021 h h13 h19 h22 h21 h5 h9 h11 h12
theorem c20629 (_x17 : p false 3 5) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c20591 h t _x40 _x27 _x23 _x37)
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20626 h t _x15 _x40 _x27 _x23 _x37)
  have h5 : ¬ p false 3 4 := fun t => c808 h h0 h3 t h4 _x15 h1
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c822 h h0 h3 h7 h4 t h1
  have h9 : ¬ p false 4 5 := fun t => c18956 h h4 h7 h3 t h1
  have h10 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h11 : ¬ p false 1 4 := fun t => c19020 h h4 h7 t _x17 h1
  have h12 : ¬ p true 1 6 := fun t => c20628 h t _x17 _x15 _x40 _x27 _x23 _x37
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c20573 h h13 h11 h7 h5 _x15 h9 t h8 _x17 h10 h3
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c623 h _x27 _x23 h15 _x37 _x40 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c20627 h t h17 h11 _x17 h5 h8 h9 _x15 h10 h7
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c17568 h h17 h13 h9 _x15 h3 h8 h1 _x17 t)
  have h20 : ¬ p false 0 6 := fun t => c17566 h t h4 h17 h13 h1 _x17 h3 _x15
  have h21 : ¬ p false 0 2 := fun t => c342 h h19 t _x15 h7 h3 h0
  exact c17061 h _x17 h5 h9 h21 h18 h4 h1 h13 h20 _x15 h3 h10
theorem c20630 (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 4 := fun t => c808 h h0 _x8 t _x20 _x15 _x14
  have h2 : ¬ p false 2 4 := fun t => c822 h h0 _x8 _x18 _x20 t _x14
  have h3 : ¬ p false 4 5 := fun t => c18956 h _x20 _x18 _x8 t _x14
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c15392 h _x12 _x21 _x9 t h1 _x3 h0 _x1 h3 _x15 _x20 _x8)
  have h5 : ¬ p false 0 6 := fun t => c330 h t h4 _x14 h0 _x8 _x18
  have h6 : ¬ p false 0 5 := fun t => c18917 h t _x18 h4 _x8 _x21
  exact c1021 h _x1 _x3 h6 h5 _x9 h2 h1 h3
theorem c20631 (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x23 : p true 0 2) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 4 := fun t => c808 h h0 _x8 t _x20 _x15 _x14
  have h2 : ¬ p false 2 4 := fun t => c822 h h0 _x8 _x18 _x20 t _x14
  have h3 : ¬ p false 4 5 := fun t => c18956 h _x20 _x18 _x8 t _x14
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 2 3 := fun t => c57 h _x23 h4 h5 _x40 _x38 t
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c20630 h t h7 _x9 _x21 _x20 _x15 _x14 _x1 _x8 _x18)
  have h9 : ¬ p false 0 5 := fun t => c18923 h h0 _x18 h8 t _x15
  have h10 : ¬ p false 0 6 := fun t => c18977 h h0 _x21 t h8 h7
  have h11 : ¬ p false 0 2 := fun t => c18982 h h0 h8 _x18 _x21 t
  exact c1026 h _x1 h11 h9 h10 _x9 h2 h1 h3
theorem c20632 (_x15 : p false 2 6) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c20591 h t _x40 _x27 _x23 _x37)
  have h3 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20626 h t _x15 _x40 _x27 _x23 _x37)
  have h11 : ¬ p false 2 4 := fun t => c822 h h0 h7 h9 h10 t h2
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c20629 h t _x15 _x40 _x27 _x23 _x37
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 h12 _x37 h14 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c20631 h t h16 h14 h10 _x15 h2 _x40 h3 h7 _x23 h9)
  have h18 : ¬ p false 2 3 := fun t => c848 h h0 h17 h10 h9 t h2
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c57 h _x23 h5 t _x40 h14 h19
  have h21 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h19 h14 _x40 t
  have h22 : ¬ p true 1 2 := fun t => c25 h h4 h5 t h19 h14 _x40
  have h23 : ¬ p true 2 6 := fun t => c725 h _x27 h4 _x40 h14 h19 t
  exact c1387 h h22 h6 h20 h1 h23 h8 h21 h15
theorem c20633 (_x20 : p false 4 6) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c20632 h t _x40 _x27 _x23 _x37
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c20591 h t _x40 _x27 _x23 _x37)
  have h4 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c18956 h _x20 h9 h7 t h3
  have h11 : ¬ p false 2 4 := fun t => c822 h h0 h7 h9 _x20 t h3
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c17241 h _x20 h1 t h7 h4)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : ¬ p false 0 5 := fun t => c18915 h h9 h12 h3 h7 t
  have h15 : ¬ p false 0 2 := fun t => c330 h h12 t h3 h0 h7 h9
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : ¬ p true 2 3 := fun t => c741 h _x27 h16 _x40 _x37 t h2
  have h18 : ¬ p true 3 5 := fun t => c737 h _x27 h16 t _x37 h13 h2
  have h19 : ¬ p true 1 6 := fun t => c419 h h16 h5 t h2 h13 _x40
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h23 : ¬ p false 1 4 := fun t => c848 h h0 t _x20 h9 h20 h3
  have h24 : ¬ p false 0 3 := fun t => c358 h h12 t h20 h3 h0 h22
  have h25 : ¬ p false 3 4 := fun t => c19019 h _x20 t h22 h21 h3
  exact c1036 h h4 h15 h24 h14 h23 h11 h25 h10
theorem c20634 (_x32 : p true 1 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : ¬ p true 0 3 := fun t => c181 h t h1 _x32 _x36 _x34 _x37
  exact c17359 h _x37 h2 _x32 _x34 _x23 _x40 _x41 _x36 h1
theorem c20635 (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : ¬ p true 0 5 := fun t => c663 h t _x23 _x36 _x41 _x37 _x38
  have h4 : ¬ p true 0 3 := fun t => c665 h t _x23 _x36 _x41 _x40 _x38
  exact c1705 h h4 h1 _x33 h2 h3 h0 _x35 _x42
theorem c20636 (_x24 : ¬ p true 0 3) (_x17 : p false 3 5) (_x35 : ¬ p true 2 5) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 5 6 := fun t => c401 h _x23 h2 _x30 _x40 t h3
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c1705 h _x24 _x29 _x33 _x39 t h0 _x35 h4)
  have h11 : ¬ p false 0 6 := fun t => c18977 h h1 h5 t h9 h6
  have h12 : ¬ p true 1 6 := fun t => c459 h h10 _x23 h3 t _x30 _x40
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c17367 h t _x15 h11 h7 _x1)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : ¬ p false 2 4 := fun t => c18988 h h8 h5 h13 t h7
  exact c19112 h h1 h8 _x14 h5 _x17 h15 h14 h6
theorem c20637 (_x9 : ¬ p false 1 4) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c20633 h t _x40 _x27 _x23 _x37
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 2 6 := fun t => c20632 h t _x40 _x27 _x23 _x37
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c20591 h t _x40 _x27 _x23 _x37)
  have h6 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h12 : ¬ p true 2 3 := fun t => c171 h _x27 h7 h11 _x37 t h4
  have h13 : ¬ p true 2 5 := fun t => c399 h _x27 h7 h11 _x40 t h4
  have h14 : ¬ p true 5 6 := fun t => c401 h _x23 h7 h11 _x40 t h4
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p true 3 5 := fun t => c20635 h t h14 h13 h12 h2 h4 _x40 _x23 _x37
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c20636 h t h18 h13 h12 h11 h3 h5 _x40 h6 h8 _x23 h9)
  have h20 : ¬ p true 1 6 := fun t => c221 h h19 _x23 h4 t h11 _x37
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c19112 h h0 h10 h5 h16 h18 t h21 h15)
  have h23 : ¬ p false 4 5 := fun t => c18955 h h10 h22 t h21 h18
  have h24 : ¬ p false 3 4 := fun t => c852 h h21 h0 h5 h22 t h10
  have h25 : ¬ p false 0 3 := fun t => c20593 h h23 _x9 h10 h1 h21 h15 t h16 h5
  exact c17312 h h10 h24 h0 h22 h15 h25 h21 h18 h23 h5 h1 h6
theorem c20638 (_x24 : p true 0 3) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c20637 h t _x40 _x27 _x23 _x37)
  have h2 : ¬ p false 4 6 := fun t => c20633 h t _x40 _x27 _x23 _x37
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c20632 h t _x40 _x27 _x23 _x37
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c20591 h t _x40 _x27 _x23 _x37)
  have h7 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p true 3 5 := fun t => c16831 h h5 _x23 _x40 h12 _x24 h10 t _x27 h0 h6
  have h14 : ¬ p true 5 6 := fun t => c669 h _x24 _x23 h5 t _x40 _x37
  have h15 : ¬ p true 2 5 := fun t => c687 h _x27 _x24 _x37 _x40 t h5
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : ¬ p false 2 4 := fun t => c824 h h1 h10 h12 h17 h6 t
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c20634 h t h19 h3 h5 _x40 _x23 _x37
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c19112 h h0 h12 h6 h17 h16 h18 h21 t
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 1 4 := fun t => c175 h _x24 h8 t h3 h5 h23
  exact c20493 h h24 h19 _x27 h3 h15 h23 h5 h14 _x40 _x24 _x23 _x37
theorem c20639 (_x33 : p true 2 3) (_x3 : p false 0 3) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 5 := fun t => c741 h _x27 t _x40 _x37 _x33 _x36
  have h5 : ¬ p true 1 6 := fun t => c179 h h0 h1 t _x36 _x33 _x37
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  exact c18888 h h3 _x3 _x14 h6 h7
theorem c20640 (_x11 : p false 1 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 5 := fun t => c842 h _x11 _x9 t _x14 _x12 _x18
  have h2 : ¬ p false 0 6 := fun t => c358 h t _x3 _x12 _x14 h0 _x11
  exact c17367 h h1 _x15 h2 _x8 _x1
theorem c20641 (_x40 : p true 4 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c20591 h t _x40 _x27 _x23 _x37)
  have h8 : ¬ p false 2 6 := fun t => c20632 h t _x40 _x27 _x23 _x37
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c20633 h t _x40 _x27 _x23 _x37
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c20637 h t _x40 _x27 _x23 _x37)
  have h13 : ¬ p true 0 3 := fun t => c20638 h t _x40 _x27 _x23 _x37
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p true 2 3 := fun t => c20639 h t h14 h9 h7 _x40 _x27 h1 _x37
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c20640 h t h16 h14 h12 h8 h7 h1 h4 h6
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c20618 h t h18 h11 _x40 _x23 _x37
  have h20 : ¬ p true 2 4 := fun t => c17359 h _x37 h13 h18 t _x23 _x40 h11 h9 h2
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  exact c13075 h h22 h16 h7 h0 h6 h14 h21 h12
theorem c20642 (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c18954 h h0 t _x19 _x18 _x12
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : ¬ p false 0 5 := fun t => c18919 h _x9 _x12 _x3 t _x19
  have h4 : ¬ p false 5 6 := fun t => c18895 h _x18 t _x9 _x19 _x12
  have h5 : ¬ p false 0 2 := fun t => c104 h _x3 t _x14 _x19 _x9 _x8
  exact c1124 h _x1 h5 h2 h3 _x11 _x15 h1 h4
theorem c20643 (_x5 : ¬ p false 0 5) (_x30 : p true 1 4) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 4 6 := fun t => c18954 h h1 t h3 h4 h5
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 0 4 := fun t => c17144 h t h9 _x1
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : ¬ p true 2 5 := fun t => c403 h h12 h11 _x30 h7 h2 t
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c1702 h _x24 _x29 _x33 _x39 h0 h13 _x40 t)
  have h15 : ¬ p true 2 4 := fun t => c445 h h12 _x23 t _x30 _x32 h14
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c18988 h h4 t h3 h16 h9
  have h18 : ¬ p false 0 2 := fun t => c96 h h8 t h16 h3 h1 h9
  exact c1124 h _x1 h18 h10 _x5 _x11 _x15 h6 h17
theorem c20644 (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p false 1 4 := fun t => c20642 h t _x15 _x14 _x11 h1 h2 h4 h5 h8 h10
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c20643 h t h13 _x15 _x11 _x32 _x33 _x24 h3 h5 h7 _x23 h9)
  have h15 : ¬ p false 2 4 := fun t => c18921 h h2 t h8 h4 h14
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c15183 h _x32 t h0 _x24 h11 h9 _x23 h3 h16 _x27 h13 _x37 h7)
  exact c15146 h h17 _x24 h11 _x23 h3 h9 h6 h16 _x27 h13 _x37 h7
theorem c20645 (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 4 6 := fun t => c18954 h h0 t h3 h5 h6
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h10 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c20644 h t _x14 _x11 _x32 _x33 _x24 _x27 _x23 _x37)
  have h15 : ¬ p false 1 4 := fun t => c820 h t h13 h5 h14 _x14 h3
  have h16 : ¬ p false 2 4 := fun t => c818 h h0 h13 h5 h14 t h3
  have h17 : ¬ p false 0 5 := fun t => c18923 h h0 h5 h9 t h14
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h21 : ¬ p true 2 5 := fun t => c423 h h20 h11 _x32 h8 h19 t
  have h22 : ¬ p true 5 6 := fun t => c445 h h20 _x23 h19 h18 _x32 t
  exact c1702 h _x24 h12 _x33 h4 h1 h21 h2 h22
theorem c20646 (_x15 : p false 2 6) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c818 h h0 _x8 _x18 _x15 t _x19
  have h2 : ¬ p false 0 5 := fun t => c18923 h h0 _x18 _x3 t _x15
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  exact c423 h h4 _x22 _x32 _x41 h3 _x35
theorem c20647 (_x11 : ¬ p false 1 6) (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 4 6 := fun t => c18954 h h0 t h2 h4 h5
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h12 : ¬ p false 0 4 := fun t => c17144 h t h10 h11
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h14 : ¬ p false 2 5 := fun t => c20645 h t _x11 _x32 _x33 _x24 _x27 _x23 _x37
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c20571 h t h14 _x27 _x23 _x37
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c20646 h t h15 _x32 h7 h8 h2 h13 h10 h4
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c17286 h h14 h18 t h10 h11)
  have h20 : ¬ p false 0 5 := fun t => c18918 h h0 h19 t h4 h5
  have h21 : ¬ p false 5 6 := fun t => c18977 h h0 t h19 h8 h5
  have h22 : ¬ p false 0 2 := fun t => c19013 h h0 h19 h4 h17 t
  exact c1124 h h11 h22 h12 h20 _x11 h18 h6 h21
theorem c20648 (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x32 : p true 1 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c858 h _x11 h0 _x19 t _x12 h2
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : ¬ p false 4 6 := fun t => c18954 h h0 t _x19 h2 _x12
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p true 3 5 := fun t => c543 h h8 h7 _x32 h6 _x37 t
  have h10 : ¬ p true 2 5 := fun t => c423 h h8 h7 _x32 h6 h4 t
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h13 : ¬ p false 0 6 := fun t => c19017 h t _x3 _x11 h12 h11
  have h14 : ¬ p false 1 4 := fun t => c842 h _x11 t _x19 h12 _x12 h2
  have h15 : ¬ p false 0 2 := fun t => c332 h _x3 t h12 h0 _x11 h2
  have h16 : ¬ p false 3 4 := fun t => c18957 h h2 t _x11 _x19 h12
  exact c1025 h _x1 h15 _x5 h13 h14 h3 h16 h5
theorem c20649 (_x32 : p true 1 6) (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c20647 h t _x32 _x33 _x24 _x27 _x23 _x37)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c20648 h t h10 _x32 h1 h2 h4 h5 _x37)
  have h12 : ¬ p false 0 6 := fun t => c18918 h h0 t h11 h9 h1
  have h13 : ¬ p false 2 5 := fun t => c18888 h h9 h2 t h11 h10
  have h14 : ¬ p false 2 6 := fun t => c18923 h h0 h9 h2 h11 t
  exact c17286 h h13 h14 h12 h7 h5
theorem c20650 (_x5 : p false 0 5) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c858 h _x11 h0 _x19 t _x12 _x18
  have h2 : ¬ p false 4 6 := fun t => c18954 h h0 t _x19 _x18 _x12
  have h3 : ¬ p false 2 6 := fun t => c18923 h h0 _x18 _x3 _x5 t
  have h4 : ¬ p false 0 2 := fun t => c328 h _x5 t _x12 _x18 _x11 h0
  have h5 : ¬ p false 0 6 := fun t => c18918 h h0 t _x5 _x18 _x12
  have h6 : ¬ p false 2 5 := fun t => c18888 h _x18 _x3 t _x5 _x11
  have h7 : ¬ p false 5 6 := fun t => c18920 h t _x3 _x11 _x12 _x5
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  exact c17270 h _x3 h1 h7 h4 _x19 h6 h2 h8 h5 _x1
theorem c20651 (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 5 := fun t => c20650 h t _x11 _x12 _x3 _x19 _x1 _x18
  have h2 : ¬ p false 2 4 := fun t => c858 h _x11 h0 _x19 t _x12 _x18
  have h3 : ¬ p false 4 6 := fun t => c18954 h h0 t _x19 _x18 _x12
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17286 h _x14 t _x6 _x8 _x1)
  have h5 : ¬ p false 3 4 := fun t => c18953 h h0 _x18 t h4 _x19
  have h6 : ¬ p false 1 4 := fun t => c844 h _x11 t _x19 _x17 _x12 h4
  have h7 : ¬ p false 0 2 := fun t => c340 h _x3 t h4 _x11 h0 _x17
  exact c1025 h _x1 h7 h1 _x6 h6 h2 h5 h3
theorem c20652 (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c858 h _x11 h0 h2 t h3 h5
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c18954 h h0 t h2 h5 h3
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h11 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h14 : ¬ p true 3 5 := fun t => c20571 h t _x14 _x27 _x23 _x37
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c20651 h t h15 _x14 _x11 h3 _x3 h2 h10 h12 h5)
  have h17 : ¬ p false 2 6 := fun t => c19016 h h0 h16 h15 _x3 t
  have h18 : ¬ p false 5 6 := fun t => c18977 h h0 t h16 _x3 h3
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  exact c17269 h _x33 _x3 h7 h20 _x23 h2 h13 h9 h19 _x27 h10
theorem c20653 (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : ¬ p false 4 6 := fun t => c18954 h h0 t h3 h6 h7
  have h9 : ¬ p true 1 6 := fun t => c20649 h t _x33 _x24 _x27 _x23 _x37
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c858 h h10 h0 h3 t h7 h6
  have h12 : ¬ p false 0 5 := fun t => c20650 h t h10 h7 h1 h3 h4 h6
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c20652 h t h10 _x33 h1 _x27 _x23 _x37)
  have h14 : ¬ p false 1 4 := fun t => c842 h h10 t h3 h13 h7 h6
  have h15 : ¬ p false 0 2 := fun t => c332 h h1 t h13 h0 h10 h6
  have h16 : ¬ p false 0 6 := fun t => c358 h t h1 h7 h13 h0 h10
  have h17 : ¬ p false 3 4 := fun t => c18957 h h6 t h10 h3 h13
  exact c1025 h h4 h15 h12 h16 h14 h11 h17 h8
theorem c20654 (_x14 : p false 2 5) (_x11 : p false 1 6) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c20653 h t _x24 _x27 _x23 _x37)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c18956 h t h10 h8 h4 _x14
  have h12 : ¬ p false 0 2 := fun t => c332 h h2 t _x14 h0 _x11 h10
  have h13 : ¬ p false 0 5 := fun t => c18888 h h10 h2 _x14 t _x11
  have h14 : ¬ p false 3 4 := fun t => c18957 h h10 t _x11 h4 _x14
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h17 : ¬ p true 1 2 := fun t => c143 h _x27 h6 t h1 _x37 h15
  have h18 : ¬ p true 2 5 := fun t => c731 h _x27 h16 t h1 _x37 h15
  have h19 : ¬ p true 5 6 := fun t => c625 h h16 _x23 h1 _x37 h15 t
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 0 6 := fun t => c18974 h h20 t _x14 h8 h2
  have h22 : ¬ p false 2 4 := fun t => c18988 h h10 h20 h4 t h8
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c1025 h h5 h12 h13 h21 t h22 h14 h11)
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h25 : ¬ p false 2 6 := fun t => c820 h h23 h8 h10 t _x14 h4
  have h26 : ¬ p true 3 5 := fun t => c735 h _x27 h16 t h1 h24 h15
  have h27 : p true 2 6 := Classical.byContradiction (fun t => c15 h h25 t)
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c16735 h h1 h26 h3 t h18 h17 _x37 _x23 h16 h15 h7 h6)
  exact c171 h _x27 h6 h28 _x37 h1 h27
theorem c20655 (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c17286 h _x14 t _x6 _x8 _x1)
  have h2 : ¬ p false 4 6 := fun t => c19024 h t h1 _x17 _x19 _x8
  have h3 : ¬ p false 0 5 := fun t => c18923 h h0 _x18 _x3 t h1
  have h4 : ¬ p false 1 4 := fun t => c19022 h t _x18 h1 _x19 _x17
  exact c20610 h _x19 h4 _x6 _x2 h3 _x17 _x11 h2 h1 _x1 _x8 _x18
theorem c20656 (_x11 : p false 1 6) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c20653 h t _x24 _x27 _x23 _x37)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h8 : ¬ p false 0 4 := fun t => c17144 h t h6 h7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c20654 h t _x11 _x24 _x27 _x23 _x37
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c20571 h t h12 _x27 _x23 _x37
  have h15 : ¬ p true 5 6 := fun t => c715 h _x27 h9 _x37 h1 h13 t
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 0 2 := fun t => c18982 h h0 h2 h11 h17 t
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c20655 h t h18 h16 h12 _x11 h2 h4 h7 h6 h11)
  have h20 : ¬ p false 2 6 := fun t => c19016 h h0 h19 h16 h2 t
  have h21 : ¬ p false 4 6 := fun t => c554 h h19 h2 h6 h0 h4 t
  have h22 : ¬ p false 1 4 := fun t => c574 h h19 h2 h16 h4 t _x11
  have h23 : ¬ p false 2 3 := fun t => c18977 h h0 h17 h19 h2 t
  have h24 : ¬ p false 3 4 := fun t => c566 h h19 h2 t h4 h0 _x11
  exact c1470 h h18 h23 h12 h20 h8 h22 h24 h21
theorem c20657 (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c20653 h t _x24 _x27 _x23 _x37)
  have h11 : ¬ p false 1 6 := fun t => c20656 h t _x24 _x27 _x23 _x37
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c207 h _x27 _x23 h10 _x37 t h12
  have h14 : ¬ p true 4 6 := fun t => c189 h _x23 h5 h12 t _x37 h10
  have h15 : ¬ p true 2 6 := fun t => c179 h h4 h5 h12 t h10 _x37
  have h16 : ¬ p true 1 2 := fun t => c261 h _x27 h4 _x37 h10 t h12
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c1387 h h16 h6 h13 h0 h15 h8 h14 t)
  have h19 : ¬ p false 2 5 := fun t => c18956 h h17 h9 h7 h2 t
  have h20 : ¬ p true 2 5 := fun t => c715 h _x27 h4 _x37 h10 t h18
  exact c14 h h19 h20
theorem c20658 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c18954 h h0 _x20 _x19 h7 t
  have h9 : ¬ p false 2 6 := fun t => c19024 h _x20 t _x17 _x19 h5
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  exact c179 h h2 h3 _x32 h11 h10 _x37
theorem c20659 (_x14 : ¬ p false 2 5) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c20657 h t _x27 _x23 _x37)
  have h1 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 3 5 := fun t => c20571 h t _x14 _x27 _x23 _x37
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c20658 h t h11 _x32 h2 _x23 _x37
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c189 h _x23 h4 _x32 h13 _x37 t
  have h15 : ¬ p true 5 6 := fun t => c657 h h0 _x23 h9 t h13 _x37
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 2 4 := fun t => c18988 h h8 h17 h2 t h6
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c181 h h0 h4 _x32 t h19 _x37
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : ¬ p false 0 3 := fun t => c20621 h t h17 h11 _x32 h12 h21 h3 h6 h8
  exact c20622 h h2 h22 h17 h11 h16 h12 h21 h3 h6 h8
theorem c20660 (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x15 : p false 2 6) (_x12 : p false 2 3) (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 4 := fun t => c18953 h h0 _x18 t _x15 _x19
  have h2 : ¬ p false 2 4 := fun t => c818 h h0 _x8 _x18 _x15 t _x19
  have h3 : ¬ p false 0 3 := fun t => c18923 h h0 _x18 t _x5 _x15
  have h4 : ¬ p false 0 2 := fun t => c342 h _x5 t _x15 _x18 _x8 h0
  exact c15248 h _x12 h1 _x9 _x19 h0 h2 _x1 h4 _x15 h3 _x8
theorem c20661 (_x15 : p false 2 6) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c18956 h t h4 h6 _x19 _x14
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c189 h _x23 h2 _x32 h8 _x37 t
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c820 h t h6 h4 _x15 _x14 _x19
  have h12 : ¬ p false 2 4 := fun t => c818 h h0 h6 h4 _x15 t _x19
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : ¬ p false 0 5 := fun t => c20660 h t h11 _x15 h10 _x19 h1 h6 h4
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c543 h h16 h2 _x32 h8 _x37 t
  have h18 : ¬ p true 5 6 := fun t => c445 h h16 _x23 h14 h13 _x32 t
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  exact c20625 h h20 h19 h10 _x32 h7 _x15 _x14 h1 h6 h4
theorem c20662 (_x32 : p true 1 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c20657 h t _x27 _x23 _x37)
  have h2 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h7 : ¬ p false 0 4 := fun t => c17144 h t h5 h6
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c20659 h t _x32 _x27 _x23 _x37)
  have h12 : ¬ p false 4 6 := fun t => c18956 h t h10 h5 h3 h11
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c189 h _x23 h8 _x32 h13 _x37 t
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c20661 h t h11 _x32 h3 _x23 _x37
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h18 : ¬ p true 2 4 := fun t => c181 h h1 h8 _x32 h17 t _x37
  have h19 : ¬ p true 1 4 := fun t => c221 h h1 _x23 h17 _x32 t _x37
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : ¬ p false 5 6 := fun t => c824 h h21 h5 h10 t h11 h20
  have h23 : ¬ p false 1 6 := fun t => c858 h t h0 h3 h20 h15 h10
  have h24 : ¬ p false 0 3 := fun t => c20642 h h21 h16 h11 h23 h15 t h3 h6 h5 h10
  have h25 : ¬ p false 0 2 := fun t => c17374 h h21 h15 h22 h24 t h3 h11 h12 h16 h5 h6
  exact c1134 h h6 h25 h24 h7 h23 h16 h12 h22
theorem c20663 (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c328 h _x5 t _x12 _x18 _x11 h0
  have h2 : ¬ p false 0 6 := fun t => c18918 h h0 t _x5 _x18 _x12
  have h3 : ¬ p false 0 3 := fun t => c18888 h _x18 t _x14 _x5 _x11
  exact c1030 h _x1 h1 h3 h2 _x9 _x13 _x16 _x20
theorem c20664 (_x14 : p false 2 5) (_x12 : p false 2 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p true 1 6 := fun t => c20662 h t _x27 _x23 _x37
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c858 h h4 h0 h2 t _x12 h6
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p false 4 6 := fun t => c18954 h h0 t h2 h6 _x12
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c20657 h t _x27 _x23 _x37)
  have h12 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h15 : ¬ p false 3 4 := fun t => c18957 h h6 t h4 h2 _x14
  have h16 : ¬ p false 1 4 := fun t => c842 h h4 t h2 _x14 _x12 h6
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p false 0 5 := fun t => c20663 h t h16 h15 _x14 h7 h9 _x12 h4 h12 h6
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c16815 h h10 h11 _x23 h19 h17 _x36 h14 t _x27 h13
  have h21 : ¬ p true 5 6 := fun t => c685 h h19 h11 _x37 h8 _x36 t
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  exact c19112 h h0 h6 _x14 h23 h22 h7 h4 _x12
theorem c20665 (_x12 : p false 2 3) (_x15 : ¬ p false 2 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 6 := fun t => c20662 h t _x27 _x23 _x37
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c20657 h t _x27 _x23 _x37)
  have h4 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c18954 h h0 t h5 h10 _x12
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p false 2 5 := fun t => c20664 h t _x12 _x36 _x27 _x23 _x37
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c20571 h t h13 _x27 _x23 _x37
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c17286 h h13 _x15 t h8 h6)
  have h17 : ¬ p true 0 5 := fun t => c689 h t h3 _x37 h12 _x36 h14
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h19 : ¬ p false 0 5 := fun t => c18887 h h16 _x12 h2 t h18
  exact c5 h h19 h17
theorem c20666 (_x14 : ¬ p false 2 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c20662 h t _x27 _x23 _x37
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h7 : ¬ p false 0 4 := fun t => c17144 h t h5 h6
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p true 3 5 := fun t => c20571 h t _x14 _x27 _x23 _x37
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c17286 h _x14 _x15 t h5 h6)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : ¬ p false 0 3 := fun t => c574 h h11 t h12 h3 _x9 h1
  have h14 : ¬ p false 0 5 := fun t => c618 h h11 t h3 _x9 h5 h9
  have h15 : ¬ p false 2 4 := fun t => c18955 h h9 t h3 h1 h12
  exact c932 h h6 h13 h7 h14 _x12 h15 _x14 _x15
theorem c20667 (_x26 : p true 0 5) (_x15 : ¬ p false 2 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c20657 h t _x27 _x23 _x37)
  have h3 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c20665 h t _x15 _x36 _x27 _x23 _x37
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c171 h _x27 h1 t _x37 h10 _x36
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c20666 h t h12 h9 _x15 _x27 _x23 _x37)
  have h14 : ¬ p false 4 6 := fun t => c18956 h t h6 h8 h4 h13
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c153 h h2 h1 t _x36 h15 _x37
  have h17 : ¬ p true 2 5 := fun t => c731 h _x27 _x26 t h10 _x37 h15
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c16735 h h10 t h3 h11 h17 h16 _x37 _x23 _x26 h15 h7 h1)
  exact c663 h _x26 _x23 _x36 h15 _x37 h18
theorem c20668 (_x15 : ¬ p false 2 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 6 := fun t => c20662 h t _x27 _x23 _x37
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c20657 h t _x27 _x23 _x37)
  have h4 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c20665 h t _x15 _x36 _x27 _x23 _x37
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c171 h _x27 h8 t _x37 h14 _x36
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c20666 h t h16 h13 _x15 _x27 _x23 _x37)
  have h18 : ¬ p false 4 6 := fun t => c18956 h t h12 h10 h5 h17
  have h19 : ¬ p false 3 4 := fun t => c18957 h h12 t h2 h5 h17
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h21 : ¬ p true 0 5 := fun t => c20667 h t _x15 _x36 _x27 _x23 _x37
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h23 : ¬ p true 2 4 := fun t => c20509 h h4 t h14 h20 h21 _x36 _x27 h3 h7 _x23 _x37
  have h24 : ¬ p false 0 6 := fun t => c18915 h h12 t h17 h10 h22
  have h25 : ¬ p false 0 3 := fun t => c18888 h h12 t h17 h22 h2
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  exact c17018 h h26 h2 h19 h18 h12 h24 h25 h5 h0 _x15 h10
theorem c20669 (_x9 : p false 1 4) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c19022 h _x9 h5 _x15 h1 t
  have h7 : ¬ p false 2 5 := fun t => c820 h _x9 h3 h5 _x15 t h1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  exact c20571 h h8 h7 _x27 _x23 _x37
theorem c20670 (_x36 : p true 2 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c20657 h t _x27 _x23 _x37)
  have h2 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c20668 h t _x36 _x27 _x23 _x37)
  have h11 : ¬ p false 1 4 := fun t => c20669 h t h10 _x27 _x23 _x37
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c171 h _x27 h5 h12 _x37 t _x36
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c18954 h h0 t h3 h9 h14
  have h16 : ¬ p false 2 5 := fun t => c20664 h t h14 _x36 _x27 _x23 _x37
  have h17 : ¬ p false 0 5 := fun t => c20660 h t h11 h10 h14 h3 h4 h7 h9
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  exact c689 h h20 h1 _x37 h18 _x36 h19
theorem c20671 (_x14 : ¬ p false 2 5) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 6 := fun t => c20670 h t _x27 _x23 _x37
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p false 1 4 := fun t => c20669 h t h2 _x27 _x23 _x37
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c818 h h0 h8 h6 h2 t h10
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p false 3 4 := fun t => c18953 h h0 h6 t h2 h10
  have h14 : ¬ p true 1 6 := fun t => c20662 h t _x27 _x23 _x37
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h19 : ¬ p true 3 5 := fun t => c20571 h t _x14 _x27 _x23 _x37
  have h20 : ¬ p true 5 6 := fun t => c395 h _x27 h17 h4 h12 h18 t
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : ¬ p false 4 6 := fun t => c19024 h t h2 h21 h10 h8
  have h24 : ¬ p false 2 3 := fun t => c20590 h h22 h2 h6 h8 h23 t h15 h21 h18 h16
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 0 5 := fun t => c51 h t h17 h4 _x37 h25 h18
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h26)
  have h28 : ¬ p false 0 3 := fun t => c18923 h h0 h6 t h27 h2
  have h29 : ¬ p false 0 2 := fun t => c342 h h27 t h2 h6 h8 h0
  have h30 : ¬ p false 0 6 := fun t => c18911 h t h2 h8 h27 h21
  exact c16849 h h30 h28 h29 h23 h6 h3 h13 h2 h8 h0 h16
theorem c20672 (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c18923 h h0 _x18 t _x5 _x15
  have h2 : ¬ p false 0 2 := fun t => c342 h _x5 t _x15 _x18 _x8 h0
  have h3 : ¬ p false 0 6 := fun t => c18915 h _x18 t _x14 _x8 _x5
  exact c16849 h h3 h1 h2 _x20 _x18 _x9 _x16 _x15 _x8 h0 _x1
theorem c20673 (_x6 : ¬ p false 0 6) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c1020 h _x1 t _x5 _x6 _x9 _x13 _x16 _x20)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c1025 h _x1 t _x5 _x6 _x9 _x13 _x16 _x20)
  exact c332 h h1 h2 _x14 h0 _x11 _x18
theorem c20674 (_x27 : p true 0 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c20641 h t _x27 _x23 _x37
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c20662 h t _x27 _x23 _x37
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p true 2 6 := fun t => c20670 h t _x27 _x23 _x37
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c818 h h0 h3 h5 h11 t h7
  have h13 : ¬ p false 3 4 := fun t => c18953 h h0 h5 t h11 h7
  have h14 : ¬ p false 1 4 := fun t => c20669 h t h11 _x27 _x23 _x37
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c20671 h t _x27 _x23 _x37)
  have h16 : ¬ p false 4 6 := fun t => c18956 h t h5 h3 h7 h15
  have h17 : ¬ p false 0 5 := fun t => c20672 h t h16 h15 h14 h13 h11 h1 h3 h5
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c20673 h t h17 h16 h15 h14 h13 h12 h9 h1 h5)
  have h19 : ¬ p false 0 3 := fun t => c350 h h18 t h3 h0 h15 h11
  have h20 : ¬ p false 0 2 := fun t => c330 h h18 t h15 h0 h3 h5
  exact c1035 h h1 h20 h19 h17 h14 h12 h13 h16
theorem c20675 (_x14 : p false 2 5) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 4 := fun t => c18953 h h0 _x18 t _x15 _x19
  have h2 : ¬ p false 2 4 := fun t => c818 h h0 _x8 _x18 _x15 t _x19
  have h3 : ¬ p false 4 6 := fun t => c18956 h t _x18 _x8 _x19 _x14
  have h4 : ¬ p false 1 4 := fun t => c820 h t _x8 _x18 _x15 _x14 _x19
  have h5 : ¬ p false 0 5 := fun t => c18915 h _x18 _x6 _x14 _x8 t
  have h6 : ¬ p false 0 2 := fun t => c330 h _x6 t _x14 h0 _x8 _x18
  have h7 : ¬ p false 0 3 := fun t => c350 h _x6 t _x8 h0 _x14 _x15
  exact c1035 h _x1 h6 h7 h5 h4 h2 h1 h3
theorem c20676 (_x9 : ¬ p false 1 4) (_x19 : p false 4 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h6 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c20675 h t _x19 _x15 h7 h5 h4 h2
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c18953 h h0 h2 t _x15 _x19
  have h11 : ¬ p false 2 4 := fun t => c818 h h0 h4 h2 _x15 t _x19
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h14 : ¬ p false 0 3 := fun t => c20120 h t _x15 _x23 h12 h6 h13 _x37
  have h15 : ¬ p true 3 5 := fun t => c53 h _x23 h12 h13 _x37 t h9
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c19024 h t _x15 h16 _x19 h4
  have h18 : ¬ p false 0 5 := fun t => c18911 h h7 _x15 h4 t h16
  have h19 : ¬ p false 0 2 := fun t => c19013 h h0 h7 h2 h16 t
  exact c1035 h h5 h19 h14 h18 _x9 h11 h10 h17
theorem c20677 (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c618 h h1 t _x19 _x9 h5 h3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h11 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h12 : ¬ p false 0 4 := fun t => c17144 h t h5 h11
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h11)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1768 h h12 _x13 _x16 _x20 h6 _x14 _x17 t)
  have h17 : ¬ p true 2 6 := fun t => c663 h h7 _x23 t h15 _x37 h8
  have h18 : ¬ p false 2 3 := fun t => c18895 h h3 h16 _x9 _x19 t
  have h19 : ¬ p false 0 3 := fun t => c550 h h1 t h5 _x9 _x19 h16
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c20536 h h14 h9 h17 h10 t h0 h7 h8 _x23 _x37)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  exact c677 h h13 h22 h21 h9 h20 h15
theorem c20678 (_x36 : ¬ p true 2 6) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p true 1 2 := fun t => c27 h _x26 h2 t _x34 _x37 _x38
  have h4 : ¬ p true 1 4 := fun t => c53 h _x23 h2 t _x37 _x38 _x35
  have h5 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c20536 h h2 _x35 _x36 _x34 t h5 _x26 _x38 _x23 _x37)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c1391 h h3 h7 h4 h0 h5 _x36 h8 t)
  exact c677 h h6 _x24 _x33 _x35 h9 h10
theorem c20679 (_x19 : p false 4 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c818 h h0 h8 h10 _x15 t _x19
  have h12 : ¬ p false 3 4 := fun t => c18953 h h0 h10 t _x15 _x19
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : ¬ p false 2 5 := fun t => c20675 h t _x19 _x15 h3 h4 h8 h10
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c20676 h t _x19 _x15 _x23 _x37)
  have h17 : ¬ p false 3 5 := fun t => c19022 h h16 h10 _x15 _x19 t
  have h18 : ¬ p false 0 5 := fun t => c618 h h3 t _x19 h16 h8 h10
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h21 : ¬ p true 1 4 := fun t => c53 h _x23 h6 t _x37 h19 h15
  have h22 : ¬ p true 1 2 := fun t => c27 h h20 h6 t h13 _x37 h19
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20677 h t h17 h16 h14 h12 h11 _x19 _x23 _x37)
  have h24 : ¬ p false 2 3 := fun t => c18954 h h0 h23 _x19 h10 t
  have h25 : ¬ p false 0 3 := fun t => c554 h h3 t h8 h0 _x19 h23
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  have h28 : p true 2 6 := Classical.byContradiction (fun t => c20678 h t h27 h26 h20 h19 h15 h13 _x23 _x37)
  have h29 : ¬ p true 4 6 := fun t => c693 h h5 h27 h19 h15 h28 t
  have h30 : ¬ p true 5 6 := fun t => c667 h h5 _x23 h28 t h19 _x37
  exact c1388 h h22 h7 h21 h1 h2 h9 h29 h30
theorem c20680 (_x38 : p true 3 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p true 1 2 := fun t => c33 h _x24 h2 t _x35 _x40 _x37
  have h4 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : ¬ p true 1 4 := fun t => c53 h _x23 h2 t _x37 _x38 _x35
  have h7 : ¬ p true 5 6 := fun t => c20481 h h6 _x35 _x34 t _x40 _x24 _x23 _x37
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c16477 h t h6 h0 _x34 _x23 h3 _x26 _x24 _x40 _x37 h4 h5)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c20536 h h2 _x35 t _x34 h7 h4 _x26 _x38 _x23 _x37)
  exact c663 h _x26 _x23 h9 h8 _x37 _x38
theorem c20681 (_x36 : p true 2 6) (_x35 : p true 2 5) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : ¬ p true 3 5 := fun t => c20680 h t _x35 h9 h8 _x26 h7 _x23 _x37
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c19013 h h1 h5 h3 h11 t
  have h13 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c33 h h8 h14 t _x35 h7 _x37
  have h16 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h18 : ¬ p true 4 6 := fun t => c689 h _x26 h8 _x37 t _x36 _x35
  have h19 : ¬ p true 5 6 := fun t => c685 h _x26 h8 _x37 h9 _x36 t
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c16477 h h18 t h0 h9 _x23 h15 _x26 h8 h7 _x37 h4 h16)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h23 : ¬ p true 2 3 := fun t => c20490 h h21 h18 _x26 h4 _x35 t h19 h7 h8 h16 _x37
  have h24 : ¬ p false 3 4 := fun t => c19018 h h1 h20 _x15 h11 t
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c15241 h h24 h25 t h6 h1 _x13 h13 h12 _x15 _x3 h17)
  exact c19021 h h20 h22 h25 h11 h26
theorem c20682 (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : ¬ p true 1 2 := fun t => c33 h h6 h5 t _x35 h3 _x37
  have h10 : ¬ p true 2 6 := fun t => c20681 h t _x35 _x13 _x3 _x26 _x15 _x23 _x37
  have h11 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c1390 h h9 h7 t h0 h11 h10 h8 _x42)
  have h13 : ¬ p true 2 3 := fun t => c55 h h6 h5 h12 h3 _x35 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h18 : ¬ p true 3 5 := fun t => c20680 h t _x35 h17 h6 _x26 h3 _x23 _x37
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h20 : ¬ p false 0 2 := fun t => c19013 h h1 h16 h15 h19 t
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h23 : ¬ p false 1 4 := fun t => c20484 h _x41 _x35 _x26 h10 _x42 h3 h6 h19 t h7 _x37
  have h24 : ¬ p false 3 4 := fun t => c19018 h h1 h22 _x15 h19 t
  exact c15241 h h24 h14 h23 h2 h1 _x13 h4 h20 _x15 _x3 h21
theorem c20683 (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p true 2 6 := fun t => c20681 h t _x35 _x13 _x3 _x26 _x15 _x23 _x37
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h11 : ¬ p true 3 5 := fun t => c20680 h t _x35 h10 h9 _x26 h8 _x23 _x37
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c19013 h h1 h6 h4 h12 t
  have h14 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c33 h h9 h15 t _x35 h8 _x37
  have h17 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h17)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1390 h h16 h17 t h0 h5 h2 h3 _x42)
  have h21 : ¬ p true 2 3 := fun t => c55 h h9 h15 h20 h8 _x35 t
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20682 h t _x42 _x35 _x13 _x3 _x26 _x15 _x23 _x37)
  have h24 : ¬ p true 1 6 := fun t => c423 h _x26 h15 t h23 h10 _x35
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c20590 h h19 _x15 h4 h18 t h22 h25 h12 _x35 h14)
  have h27 : ¬ p false 3 4 := fun t => c19018 h h1 h26 _x15 h12 t
  have h28 : ¬ p false 1 4 := fun t => c19021 h h26 h19 h22 h12 t
  exact c15241 h h27 h22 h28 h7 h1 _x13 h14 h13 _x15 _x3 h18
theorem c20684 (_x35 : p true 2 5) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p true 3 5 := fun t => c20680 h t _x35 h1 h2 _x26 h4 _x23 _x37
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c19013 h h0 h6 h12 h14 t
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c20683 h t _x35 _x13 _x3 _x26 _x15 _x23 _x37)
  have h17 : ¬ p true 4 6 := fun t => c657 h h2 _x23 _x35 h16 t _x37
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c20481 h t _x35 h1 h16 h4 h2 _x23 _x37)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : ¬ p true 2 3 := fun t => c55 h h2 h8 h18 h4 _x35 t
  have h21 : ¬ p false 3 4 := fun t => c19018 h h0 h19 _x15 h14 t
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c15241 h h21 h22 t h3 h0 _x13 h7 h15 _x15 _x3 h10)
  exact c846 h h0 h23 h19 _x15 h22 h14
theorem c20685 (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c669 h h1 _x23 t _x42 h3 _x37
  have h5 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : ¬ p true 1 6 := fun t => c429 h _x23 h6 t _x42 h3 h7
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h16 : ¬ p true 2 5 := fun t => c20684 h t _x13 _x3 h15 _x15 _x23 _x37
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c330 h h14 t h17 h0 h10 h12
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h21 : ¬ p false 3 4 := fun t => c808 h h0 h10 t h20 _x15 h17
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c1036 h h5 h18 _x3 _x5 t _x13 h21 h2)
  have h23 : ¬ p false 2 3 := fun t => c848 h h0 h22 h20 h12 t h17
  have h24 : ¬ p false 3 5 := fun t => c19020 h h20 h12 h22 t h17
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c17 h h24 t)
  have h27 : ¬ p true 1 4 := fun t => c57 h _x23 h6 t h3 h26 h25
  exact c20541 h h27 h8 h19 h6 h13 h4 _x41 h3 h15 h26 h9 _x37
theorem c20686 (_x42 : p true 5 6) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 2 5 := fun t => c20684 h t _x13 _x3 h7 _x15 _x23 _x37
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c330 h h6 t h9 h0 h2 h4
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c429 h _x23 h16 t _x42 h14 h11
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20685 h t _x42 _x13 _x3 _x5 _x15 _x23 _x37)
  have h20 : ¬ p true 2 3 := fun t => c625 h h7 _x23 t _x37 h19 _x42
  have h21 : ¬ p true 3 5 := fun t => c645 h h12 _x23 h11 h19 _x42 t
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h21)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20616 h h23 h22 h18 t _x15 h9 h15 h2 h4)
  have h25 : ¬ p false 1 4 := fun t => c848 h h0 t h24 h4 h22 h9
  have h26 : ¬ p false 3 4 := fun t => c850 h h18 h0 h9 h22 t h24
  exact c15241 h h26 h22 h25 h13 h0 _x13 h15 h10 _x15 _x3 h2
theorem c20687 (_x17 : p false 3 5) (_x41 : p true 4 6) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 5 6 := fun t => c20686 h t _x13 _x3 _x5 _x15 _x23 _x37
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 2 5 := fun t => c20684 h t _x13 _x3 h2 _x15 _x23 _x37
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h6 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c17568 h h1 t h5 _x15 h9 _x13 h4 _x17 _x5
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c189 h _x23 h7 h13 _x41 _x37 t
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20625 h h1 _x17 h15 h13 t _x15 h4 h6 h9 h11)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c20630 h _x3 h15 t h1 h16 _x15 h4 h6 h9 h11)
  exact c19814 h h16 h4 _x15 h17 _x17
theorem c20688 (_x20 : p false 4 6) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c20630 h _x3 _x12 t _x21 _x20 _x15 _x14 _x1 _x8 _x18)
  exact c848 h h0 h1 _x20 _x18 _x12 _x14
theorem c20689 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20599 h _x13 _x19 _x3 _x12 _x21 _x11 t _x15 _x14 _x1 _x8 _x18)
  exact c20688 h h0 _x12 _x21 _x18 _x3 _x15 _x14 _x1 _x8
theorem c20690 (_x41 : p true 4 6) (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 5 6 := fun t => c20686 h t _x13 _x3 _x5 _x15 _x23 _x37
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 2 5 := fun t => c20684 h t _x13 _x3 h3 _x15 _x23 _x37
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h10 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c20687 h t _x41 _x13 _x3 _x5 _x15 _x23 _x37
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c27 h h3 h11 t h6 _x37 h17
  have h19 : ¬ p true 1 6 := fun t => c543 h h3 h11 t _x41 _x37 h17
  have h20 : ¬ p true 2 6 := fun t => c663 h h3 _x23 t _x41 _x37 h17
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1390 h h18 h12 t h0 h9 h20 h14 h1)
  have h23 : ¬ p true 2 3 := fun t => c57 h _x23 h11 h22 h8 h17 t
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  exact c20689 h h24 h21 h5 h15 _x15 h7 _x3 h2 _x13 h10 h13
theorem c20691 (_x13 : ¬ p false 2 4) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h15 : ¬ p true 2 5 := fun t => c20684 h t _x13 _x3 h3 _x15 _x23 _x37
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c330 h h7 t h16 h0 h11 h13
  have h18 : ¬ p true 5 6 := fun t => c20686 h t _x13 _x3 _x5 _x15 _x23 _x37
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p true 4 6 := fun t => c20690 h t _x13 _x3 _x5 _x15 _x23 _x37
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h22 : ¬ p false 3 4 := fun t => c808 h h0 h11 t h21 _x15 h16
  have h23 : ¬ p false 2 3 := fun t => c20688 h h21 t h19 h13 _x3 _x15 h16 h8 h11
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c1036 h h8 h17 _x3 _x5 t _x13 h22 h4)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h26 : ¬ p false 3 5 := fun t => c19020 h h21 h13 h24 t h16
  have h27 : ¬ p true 1 2 := fun t => c23 h h3 h9 t h25 _x37 h5
  have h28 : p true 3 5 := Classical.byContradiction (fun t => c17 h h26 t)
  have h29 : p true 1 4 := Classical.byContradiction (fun t => c16477 h h20 t h1 h14 _x23 h27 h3 h2 h5 _x37 h6 h10)
  exact c57 h _x23 h9 h29 h5 h28 h25
theorem c20692 (_x14 : p false 2 5) (_x33 : p true 2 3) (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h5 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 0 2 := fun t => c330 h h3 t _x14 h0 h6 h8
  have h10 : ¬ p false 4 6 := fun t => c822 h h0 h6 h8 t _x13 _x14
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c625 h h1 _x23 _x33 _x37 h11 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c18891 h h0 h8 h13 _x13 t
  have h15 : ¬ p false 1 4 := fun t => c824 h t h6 h8 h13 _x14 _x13
  exact c1033 h h4 h9 _x3 _x5 h15 h14 _x19 h10
theorem c20693 (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x27 : ¬ p true 0 6) (_x29 : ¬ p true 1 3) (_x39 : ¬ p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1388 h _x28 _x29 _x30 h0 _x27 _x39 t _x42)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1390 h _x28 _x29 _x30 h0 _x27 t _x39 _x42)
  exact c679 h _x26 _x24 _x33 h2 h1 _x40
theorem c20694 (_x33 : p true 2 3) (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h5 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : ¬ p true 1 2 := fun t => c23 h h2 h6 t _x33 _x37 h3
  have h10 : ¬ p false 2 5 := fun t => c20692 h t _x33 _x13 _x3 _x5 _x19 _x23 _x37
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c55 h h1 h6 t h3 h11 _x33
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c20693 h t h12 h9 _x33 h1 h2 h3 h4 h7 h8)
  have h14 : ¬ p true 2 6 := fun t => c669 h h1 _x23 t h13 h3 _x37
  have h15 : ¬ p true 4 6 := fun t => c657 h h1 _x23 h11 h13 t _x37
  exact c1391 h h9 h7 h12 h0 h4 h14 h8 h15
theorem c20695 (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h3 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : ¬ p false 2 5 := fun t => c822 h h0 h7 h9 h10 _x13 t
  have h12 : ¬ p false 3 5 := fun t => c854 h h1 h0 t _x12 _x13 h10
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h15 : ¬ p true 1 4 := fun t => c53 h _x23 h5 t _x37 h14 h13
  exact c20541 h h15 _x32 h4 h5 h2 _x36 _x41 _x40 _x26 h14 h6 _x37
theorem c20696 (_x42 : p true 5 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p true 1 6 := fun t => c549 h _x24 h5 t _x42 h3 _x37
  have h11 : ¬ p true 2 6 := fun t => c669 h _x24 _x23 t _x42 h3 _x37
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20695 h t h11 h10 _x12 _x13 _x26 h3 _x23 _x37)
  have h14 : ¬ p true 2 5 := fun t => c657 h _x24 _x23 t _x42 h13 _x37
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c822 h h0 h7 h9 t _x13 h15
  have h17 : ¬ p false 3 5 := fun t => c20616 h t _x12 h12 h16 _x15 h15 h4 h7 h9
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c525 h _x24 h5 t h13 _x42 h18
  have h20 : ¬ p true 2 4 := fun t => c645 h _x24 _x23 t h13 _x42 h18
  exact c16841 h _x26 h20 h19 _x42 h14 _x23 h1 h13 h11 _x37 h6 h18 h5
theorem c20697 (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h3 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c20691 h t _x3 _x5 _x15 _x23 _x37)
  have h12 : ¬ p true 2 3 := fun t => c20694 h t h11 _x3 _x5 h2 _x23 _x37
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p true 5 6 := fun t => c20696 h t h13 h11 h10 h1 _x15 _x23 _x37
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c792 h h0 h7 h13 h11 t h15
  have h17 : ¬ p false 3 4 := fun t => c18891 h h0 h9 h15 h11 t
  have h18 : ¬ p false 1 4 := fun t => c828 h h0 t h11 h13 h9 h15
  have h19 : ¬ p false 0 2 := fun t => c322 h h4 t h13 h7 h0 h15
  exact c1033 h h5 h19 _x3 _x5 h18 h17 h2 h16
theorem c20698 (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 4 := fun t => c19032 h _x9 t _x3 _x6 _x15
  have h2 : ¬ p false 3 5 := fun t => c19016 h h0 _x6 t _x3 _x15
  have h3 : ¬ p false 4 6 := fun t => c18894 h t _x9 _x12 _x6 _x3
  have h4 : ¬ p false 5 6 := fun t => c18977 h h0 t _x6 _x3 _x12
  exact c17956 h h2 h4 _x13 _x18 _x4 h1 h3 _x3 _x14 _x15
theorem c20699 (_x41 : p true 4 6) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x38 : p true 3 5) (_x30 : ¬ p true 1 4) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h2 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 _x37 _x41 t
  have h5 : ¬ p true 2 6 := fun t => c663 h _x26 _x23 t _x41 _x37 _x38
  exact c1390 h _x28 h2 _x30 h0 h1 h5 h3 h4
theorem c20700 (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h7 : ¬ p false 0 4 := fun t => c17144 h t h5 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h6)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c20697 h t _x5 _x15 _x23 _x37)
  have h14 : ¬ p true 1 4 := fun t => c20120 h h13 _x15 _x23 h9 h2 t _x37
  have h15 : ¬ p false 3 5 := fun t => c19016 h h0 h3 t h13 _x15
  have h16 : ¬ p false 2 5 := fun t => c350 h h3 h13 h5 h0 t _x15
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h20 : ¬ p false 2 4 := fun t => c230 h h3 h13 h5 h17 t _x15
  have h21 : ¬ p true 1 2 := fun t => c31 h h8 h9 t h19 h18 _x37
  have h22 : ¬ p false 2 3 := fun t => c20698 h t h20 h17 h16 h13 _x15 h3 h7 h11
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 4 6 := fun t => c20699 h t h23 h21 h18 h14 h12 _x23 _x37
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c1388 h h21 h4 h14 h1 h2 h10 h24 t)
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c1391 h h21 h4 h14 h1 h2 t h10 h24)
  exact c717 h h12 h8 _x37 h23 h26 h25
theorem c20701 (_x15 : p false 2 6) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h7 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c20679 h t _x15 _x23 _x37
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c20700 h t _x15 _x23 _x37)
  have h14 : ¬ p false 0 3 := fun t => c18923 h h0 h10 t h13 _x15
  have h15 : ¬ p false 2 3 := fun t => c18918 h h0 h3 h13 h10 t
  have h16 : ¬ p false 2 5 := fun t => c18915 h h10 h3 t h8 h13
  have h17 : ¬ p false 3 5 := fun t => c18911 h h3 _x15 h8 h13 t
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h22 : ¬ p true 1 2 := fun t => c25 h h5 h6 t h19 h21 h12
  have h23 : ¬ p true 1 4 := fun t => c55 h h18 h6 t h12 h20 h19
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  have h25 : ¬ p false 2 4 := fun t => c492 h h3 h13 h0 h24 t _x15
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h25 t)
  have h27 : ¬ p true 5 6 := fun t => c20481 h h23 h20 h26 t h12 h18 _x23 _x37
  have h28 : p true 4 6 := Classical.byContradiction (fun t => c1388 h h22 h7 h23 h1 h2 h9 t h27)
  have h29 : p true 2 6 := Classical.byContradiction (fun t => c1390 h h22 h7 h23 h1 h2 t h9 h27)
  exact c693 h h5 h18 h21 h20 h29 h28
theorem c20702 (_x30 : ¬ p true 1 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 2 5 := fun t => c18915 h h5 h3 t h7 _x5
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h13 : ¬ p false 0 4 := fun t => c17144 h t h7 h12
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h12)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h17 : ¬ p false 4 5 := fun t => c618 h h3 _x5 t h16 h7 h5
  have h18 : ¬ p false 3 4 := fun t => c612 h h3 _x5 h0 h16 t h5
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h20 : ¬ p true 5 6 := fun t => c669 h _x24 _x23 h11 t h19 _x37
  have h21 : ¬ p true 1 2 := fun t => c33 h _x24 h15 t h9 h19 _x37
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c1388 h h21 h6 _x30 h1 h2 h4 t h20)
  have h24 : ¬ p false 0 2 := fun t => c18917 h _x5 h5 t h7 h22
  have h25 : ¬ p true 3 5 := fun t => c693 h h14 _x24 t h9 h11 h23
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c1468 h h24 _x12 h8 h10 h13 h18 h17 t)
  have h27 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h25)
  exact c614 h h3 _x5 h27 h7 h16 h26
theorem c20703 (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 1 6 := fun t => c179 h h5 h4 t h2 h6 _x37
  have h8 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c18915 h h13 h9 t h11 _x5
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c20702 h t _x5 _x12 _x24 _x23 _x37)
  have h17 : ¬ p true 4 5 := fun t => c55 h _x24 h4 h16 t h15 h6
  have h18 : ¬ p true 0 5 := fun t => c51 h t h4 h16 _x37 h6 h15
  have h19 : ¬ p true 4 6 := fun t => c175 h _x24 h4 h16 t h2 h6
  have h20 : ¬ p true 3 5 := fun t => c53 h _x23 h4 h16 _x37 t h15
  exact c1899 h h18 h0 h20 h17 h8 h7 h12 h19
theorem c20704 (_x30 : p true 1 4) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p false 0 5 := fun t => c20703 h t _x12 h6 _x23 _x37
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c717 h h8 h4 _x37 h5 h2 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h14 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h16 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p true 2 5 := fun t => c51 h h8 h13 _x30 _x37 h5 t
  have h19 : ¬ p true 4 6 := fun t => c175 h h6 h13 _x30 t h2 h5
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h22 : ¬ p false 0 2 := fun t => c330 h h12 t h20 h0 h15 h17
  have h23 : ¬ p false 4 5 := fun t => c18956 h h21 h17 h15 t h20
  have h24 : ¬ p false 2 4 := fun t => c822 h h0 h15 h17 h21 t h20
  have h25 : ¬ p false 3 4 := fun t => c18978 h h21 h10 h15 t h20
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c1036 h h3 h22 _x3 h7 t h24 h25 h23)
  have h28 : ¬ p true 3 5 := fun t => c57 h _x23 h13 _x30 h26 t h5
  have h29 : ¬ p false 3 5 := fun t => c19020 h h21 h17 h27 t h20
  exact c17 h h29 h28
theorem c20705 (_x41 : ¬ p true 4 6) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 4 := fun t => c20704 h t _x12 _x3 _x23 _x37
  have h2 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p false 0 5 := fun t => c20703 h t _x12 h7 _x23 _x37
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c717 h h9 h5 _x37 h6 h3 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h13 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c17144 h t h14 h4
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h17 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c1388 h t h13 h1 h0 h12 h17 _x41 h10)
  have h21 : ¬ p true 4 5 := fun t => c23 h h9 h16 h20 h6 _x37 t
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p false 2 4 := fun t => c18988 h h18 h11 h22 t h14
  have h24 : ¬ p false 2 5 := fun t => c18956 h h19 h18 h14 h22 t
  exact c932 h h4 _x3 h15 h8 _x12 h23 h24 h2
theorem c20706 (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 1 6 := fun t => c179 h h4 h5 t h2 h7 _x37
  have h9 : ¬ p false 0 5 := fun t => c20703 h t _x12 h0 _x23 _x37
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c717 h h10 h4 _x37 h7 h2 t
  have h12 : ¬ p true 1 4 := fun t => c20704 h t _x12 _x3 _x23 _x37
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20705 h t _x12 _x3 _x23 _x37)
  have h14 : ¬ p true 4 5 := fun t => c679 h h10 h0 h7 h2 h13 t
  have h15 : ¬ p true 2 5 := fun t => c689 h h10 h0 _x37 h13 h2 t
  have h16 : ¬ p true 3 5 := fun t => c663 h h10 _x23 h2 h13 _x37 t
  have h17 : ¬ p true 1 2 := fun t => c153 h h0 h5 t h2 h13 _x37
  exact c1337 h h17 h6 h12 h8 h15 h16 h14 h11
theorem c20707 (_x41 : p true 4 6) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c20706 h t _x3 _x23 _x37)
  have h6 : ¬ p false 0 5 := fun t => c18918 h h0 h2 t h4 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p true 2 5 := fun t => c689 h h7 h8 _x37 _x41 h10 t
  have h16 : ¬ p true 3 5 := fun t => c663 h h7 _x23 h10 _x41 _x37 t
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h19 : ¬ p false 0 2 := fun t => c330 h h2 t h17 h0 h14 h4
  have h20 : ¬ p false 4 6 := fun t => c848 h h0 _x9 t h4 h5 h17
  have h21 : ¬ p false 2 4 := fun t => c16723 h t h19 _x3 _x9 h6 h9 h4 h20 h14 h18 h17 h11
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  have h23 : ¬ p true 1 6 := fun t => c181 h h8 h12 t h10 h22 _x37
  have h24 : ¬ p true 5 6 := fun t => c685 h h7 h8 _x37 h22 h10 t
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  exact c19112 h h0 h4 h17 h26 h18 h21 h25 h5
theorem c20708 (_x30 : ¬ p true 1 4) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c20706 h t _x3 _x23 _x37)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h7 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h10 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h13 : ¬ p true 4 6 := fun t => c20707 h t h12 _x3 _x23 _x37
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c18954 h h0 h14 t h11 h2
  have h16 : ¬ p false 2 5 := fun t => c848 h h0 h12 h14 h11 h2 t
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : ¬ p true 5 6 := fun t => c669 h h3 _x23 h5 t h17 _x37
  have h20 : ¬ p true 1 2 := fun t => c33 h h3 h8 t h18 h17 _x37
  exact c1388 h h20 h9 _x30 h1 h6 h10 h13 h19
theorem c20709 (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c20708 h t _x3 _x23 _x37)
  have h2 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c20706 h t _x3 _x23 _x37)
  have h7 : ¬ p false 0 5 := fun t => c18918 h h0 h3 t h5 h6
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c18954 h h0 _x20 t h5 h6
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c669 h h8 _x23 h10 t h16 _x37
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c792 h h0 h14 h6 t _x20 h18
  have h20 : ¬ p false 0 2 := fun t => c322 h h3 t h6 h14 h0 h18
  have h21 : ¬ p false 3 4 := fun t => c18890 h h0 _x20 h6 h18 t
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c1036 h h11 h20 _x3 h7 t h19 h21 h15)
  have h23 : ¬ p false 2 5 := fun t => c848 h h0 h22 _x20 h5 h6 t
  have h24 : ¬ p false 3 5 := fun t => c19021 h _x20 h18 h6 t h22
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c17 h h24 t)
  exact c53 h _x23 h12 h1 _x37 h26 h25
theorem c20710 (_x3 : ¬ p false 0 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h6 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c20706 h t _x3 _x23 _x37)
  have h10 : ¬ p false 0 5 := fun t => c18918 h h0 h4 t h7 h9
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c20708 h t _x3 _x23 _x37)
  have h13 : ¬ p true 1 6 := fun t => c221 h h8 _x23 h2 t h12 _x37
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c20709 h t _x3 _x23 _x37
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c663 h h11 _x23 h2 h16 _x37 t
  have h18 : ¬ p false 1 4 := fun t => c20707 h h16 t _x3 _x23 _x37
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h20 : ¬ p false 5 6 := fun t => c20587 h h18 _x3 h10 t h15 h9 h14 h19 h5 h7
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 4 5 := fun t => c669 h h8 _x23 h2 h21 t _x37
  have h23 : ¬ p true 2 4 := fun t => c685 h h11 h8 _x37 t h2 h21
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  exact c858 h h14 h0 h24 h25 h9 h7
theorem c20711 (_x30 : p true 1 4) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x23 : p true 0 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 2 4 := fun t => c397 h h1 h4 _x30 t h2 h0
  have h6 : ¬ p true 4 5 := fun t => c401 h _x23 h4 _x30 t h0 h2
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : ¬ p false 4 6 := fun t => c18670 h t _x1 _x8 _x15 _x3 h7
  exact c17265 h _x5 h7 _x21 _x2 _x17 h8 h9 _x15 h3 _x1
theorem c20712 (_x12 : p false 2 3) (_x23 : p true 0 2) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c20710 h t _x23 _x37)
  have h2 : ¬ p false 2 6 := fun t => c20701 h t _x23 _x37
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p true 0 6 := fun t => c20674 h t _x23 _x37
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c20392 h t _x23 _x37
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c20570 h t _x23 _x37
  have h9 : ¬ p false 0 4 := fun t => c17144 h t h7 h8
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h8)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h12 : ¬ p true 3 6 := fun t => c20363 h t _x37
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c18918 h h0 h5 t h13 _x12
  have h15 : ¬ p false 5 6 := fun t => c18977 h h0 t h5 h1 _x12
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : ¬ p true 2 3 := fun t => c717 h h16 h10 _x37 t h3 h17
  have h19 : ¬ p true 3 5 := fun t => c667 h h10 _x23 h3 h17 t _x37
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : ¬ p false 0 2 := fun t => c19013 h h0 h5 h13 h20 t
  have h22 : ¬ p true 1 4 := fun t => c20711 h t h21 h20 h15 h14 h1 h2 h8 h7 _x23
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h24 : ¬ p false 4 6 := fun t => c18894 h t h23 _x12 h5 h1
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c20 h h24 t)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c1124 h h8 h21 h9 h14 t h2 h24 h15)
  have h27 : ¬ p false 2 5 := fun t => c358 h h5 h1 _x12 t h0 h26
  have h28 : ¬ p false 4 5 := fun t => c574 h h5 h1 h20 t h23 h26
  have h29 : ¬ p false 2 4 := fun t => c238 h h5 h1 _x12 t h23 h26
  have h30 : p true 2 5 := Classical.byContradiction (fun t => c14 h h27 t)
  have h31 : p true 4 5 := Classical.byContradiction (fun t => c19 h h28 t)
  have h32 : p true 2 4 := Classical.byContradiction (fun t => c13 h h29 t)
  have h33 : ¬ p true 0 3 := fun t => c689 h h16 t _x37 h25 h3 h30
  exact c20522 h h11 h32 h18 h19 h25 h3 h30 h31 h16 h33 h12
end A5.SevenCert
