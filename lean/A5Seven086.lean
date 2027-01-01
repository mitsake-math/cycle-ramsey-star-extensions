import A5Seven085
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c18511 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 4 := fun t => c18509 h t _x11 _x20 _x13 _x2 _x31
  have h2 : ¬ p false 0 3 := fun t => c17407 h h1 t _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h1 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p false 3 5 := fun t => c24 h h5 h4 h0 _x12 t h8
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c18510 h t h9 _x12 h3 h5 _x11 _x20 _x13 _x2 h8)
  have h12 : ¬ p true 1 4 := fun t => c571 h h11 h3 h10 _x31 t h6
  have h13 : ¬ p true 2 5 := fun t => c691 h h11 h3 h10 t h7 h6
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : ¬ p false 1 3 := fun t => c36 h h5 h4 t _x12 h15 h8
  have h17 : ¬ p false 0 6 := fun t => c454 h t _x2 h15 h8 h14 _x11
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  exact c6727 h h9 h17 h18
theorem c18512 (_x27 : p true 0 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p true 0 4 := fun t => c18509 h t _x11 _x20 _x13 _x2 _x31
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p false 5 6 := fun t => c440 h h3 _x2 h0 _x11 t h1
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 2 3 := fun t => c18511 h t _x11 _x20 _x13 _x2 _x31
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c793 h _x31 t h9 h5 h4 h7
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c72 h h3 _x2 h0 h11 t h1
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c17407 h h2 t _x2
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c673 h t h15 h9 h5 h4 h7
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c70 h h17 _x2 h0 h11 t h1
  have h19 : ¬ p true 1 4 := fun t => c571 h _x27 h15 h13 _x31 t h4
  have h20 : ¬ p true 2 5 := fun t => c691 h _x27 h15 h13 t h5 h4
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : ¬ p false 2 6 := fun t => c458 h h17 _x2 t _x11 h21 h1
  have h24 : ¬ p false 0 6 := fun t => c18496 h t h8 h22 h17 h11 h14 _x11 _x20 _x13 _x2 h1
  exact c1718 h h14 h8 h18 h12 h24 h23 _x20 h6
theorem c18513 (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 0 4 := fun t => c18509 h t _x11 _x20 _x13 _x2 _x31
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c17407 h h4 t _x2
  have h7 : ¬ p false 5 6 := fun t => c440 h h5 _x2 h0 _x11 t h3
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : ¬ p false 2 3 := fun t => c18511 h t _x11 _x20 _x13 _x2 _x31
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c673 h t h8 h11 h2 h1 h9
  have h13 : ¬ p true 1 3 := fun t => c793 h _x31 t h11 h2 h1 h9
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h13)
  have h16 : ¬ p false 3 4 := fun t => c70 h h14 _x2 h0 h15 t h3
  have h17 : ¬ p false 3 5 := fun t => c72 h h5 _x2 h0 h15 t h3
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : ¬ p true 1 2 := fun t => c745 h _x31 t h11 h18 h1 h9
  have h21 : ¬ p true 0 2 := fun t => c645 h h8 t h2 h1 h9 h19
  have h22 : ¬ p true 1 6 := fun t => c855 h t _x31 h19 h11 h2 h1
  have h23 : ¬ p true 0 6 := fun t => c18512 h t _x11 _x20 _x13 _x2 _x31
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h23)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c895 h h21 h4 h12 h23 h20 h13 t h22)
  have h26 : ¬ p false 2 5 := fun t => c18496 h h24 h10 t h14 h15 h6 _x11 _x20 _x13 _x2 h3
  have h27 : ¬ p true 2 6 := fun t => c847 h _x31 h25 h1 t h11 h19
  have h28 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h27)
  have h29 : ¬ p false 1 5 := fun t => c460 h h5 _x2 h28 _x11 t h3
  have h30 : ¬ p false 1 4 := fun t => c458 h h14 _x2 h28 _x11 t h3
  exact c1762 h h30 _x13 h16 _x20 h29 h26 h17 h7
theorem c18514 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x30 : p true 1 4) (_x6 : p false 0 6) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 0 1 := fun t => c187 h _x24 t _x32 _x41 _x34 _x33
  have h1 : ¬ p true 2 6 := fun t => c241 h _x25 _x24 _x33 t _x32 _x30
  have h2 : ¬ p true 2 5 := fun t => c677 h _x25 _x24 _x33 t _x42 _x41
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  exact c278 h _x6 h3 _x8 _x17 h5 h4
theorem c18515 (_x14 : p false 2 5) (_x24 : ¬ p true 0 3) (_x8 : p false 1 3) (_x30 : p true 1 4) (_x6 : p false 0 6) (_x38 : ¬ p true 3 5) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h0 _x8 h1 t
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p true 3 6 := fun t => c829 h _x31 _x30 _x34 _x33 t h3
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 1 3 := fun t => c793 h _x31 t _x33 _x34 _x41 h3
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 h1 h7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c650 h _x6 _x2 _x14 h7 t h5
  have h11 : ¬ p false 0 5 := fun t => c374 h _x6 t _x14 h0 _x8 h5
  have h12 : ¬ p false 0 1 := fun t => c266 h _x6 t h0 _x14 h1 h5
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h16 : ¬ p true 0 2 := fun t => c625 h h14 t _x33 h13 _x41 h3
  have h17 : ¬ p true 1 2 := fun t => c745 h _x31 t _x33 h13 _x41 h3
  have h18 : ¬ p true 2 6 := fun t => c837 h _x31 _x30 h13 _x33 t h3
  exact c17862 h _x38 h4 _x6 h17 _x34 _x24 h9 h15 _x14 h16 h6 h18
theorem c18516 (_x8 : p false 1 3) (_x9 : ¬ p false 1 4) (_x6 : p false 0 6) (_x33 : p true 2 3) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c855 h h5 _x31 t _x33 h2 h3
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 h7 h8
  have h10 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h0 _x8 h7 t
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : ¬ p true 3 6 := fun t => c829 h _x31 h1 h2 _x33 t h12
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 h0 t h7 h14
  have h16 : ¬ p true 0 3 := fun t => c18514 h t h12 h11 _x8 h1 _x6 h7 _x33 h5 h3 h2
  have h17 : ¬ p false 2 5 := fun t => c18515 h t h16 _x8 h1 _x6 h6 _x33 h3 h2 _x2 _x31
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c1780 h h9 _x9 _x13 _x20 t h15 h17 h10)
  have h20 : ¬ p true 3 4 := fun t => c851 h h5 _x31 h18 _x33 t h3
  have h21 : ¬ p false 3 4 := fun t => c70 h h19 _x2 h0 _x8 t h8
  exact c16 h h21 h20
theorem c18517 (_x29 : p true 1 3) (_x27 : ¬ p true 0 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 3 5 := fun t => c855 h _x32 _x31 t _x33 _x34 _x41
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h9 : ¬ p true 2 6 := fun t => c799 h _x31 _x29 _x33 t _x41 h7
  have h10 : ¬ p true 3 6 := fun t => c859 h _x32 _x31 h7 _x34 _x33 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  exact c13356 h h3 h4 h12 h6 h0 h11 _x2 h1 h8
theorem c18518 (_x27 : ¬ p true 0 6) (_x33 : p true 2 3) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c855 h h4 _x31 t _x33 h1 h2
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 1 3 := fun t => c18517 h t _x27 _x33 h4 h2 h1 _x2 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 h10 h6 h7
  have h12 : ¬ p false 5 6 := fun t => c310 h h8 _x2 h0 h10 h6 t
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c18516 h h10 t h8 _x33 _x20 _x13 _x2 _x31)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h16 : ¬ p false 0 3 := fun t => c76 h t _x2 h0 h13 h7 h6
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c237 h h14 h17 _x33 t h4 h2
  have h19 : ¬ p true 0 1 := fun t => c187 h h17 t h4 h2 h1 _x33
  have h20 : ¬ p true 2 5 := fun t => c677 h h14 h17 _x33 t h15 h2
  have h21 : ¬ p true 0 5 := fun t => c673 h t h17 _x33 h1 h2 h15
  have h22 : ¬ p true 1 4 := fun t => c18514 h h17 h15 h14 h10 t h8 h6 _x33 h4 h2 h1
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h19)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c1361 h h19 h18 h9 h22 h21 h20 h5 t)
  have h25 : ¬ p false 3 6 := fun t => c518 h h8 h23 h13 h7 h6 t
  have h26 : ¬ p true 3 6 := fun t => c859 h h4 _x31 h24 h1 _x33 t
  exact c18 h h25 h26
theorem c18519 (_x8 : p false 1 3) (_x6 : p false 0 6) (_x33 : p true 2 3) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c18518 h t _x33 _x20 _x13 _x2 _x31)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c855 h h5 _x31 t _x33 h2 h3
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 h7 h8
  have h10 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h0 _x8 h7 t
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c18516 h _x8 t _x6 _x33 _x20 _x13 _x2 _x31)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : ¬ p false 0 3 := fun t => c76 h t _x2 h0 h11 h8 h7
  have h15 : ¬ p true 1 2 := fun t => c475 h h1 h12 h2 t _x31 h13
  have h16 : ¬ p true 2 5 := fun t => c479 h h1 h12 h2 t _x31 h5
  have h17 : ¬ p true 1 3 := fun t => c257 h h1 h12 h2 _x33 t h5
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h19 : ¬ p true 0 1 := fun t => c187 h h18 t h5 h3 h2 _x33
  have h20 : ¬ p true 0 5 := fun t => c673 h t h18 _x33 h2 h3 h13
  have h21 : ¬ p true 1 4 := fun t => c18514 h h18 h13 h12 _x8 t _x6 h7 _x33 h5 h3 h2
  have h22 : ¬ p true 4 5 := fun t => c671 h h1 h18 _x33 h2 t h13
  exact c1361 h h19 h15 h17 h21 h20 h16 h6 h22
theorem c18520 (_x6 : p false 0 6) (_x33 : p true 2 3) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c18518 h t _x33 _x20 _x13 _x2 _x31)
  have h2 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p false 1 3 := fun t => c18519 h t _x6 _x33 _x20 _x13 _x2 _x31
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c793 h _x31 h8 _x33 h5 h4 t
  have h10 : ¬ p true 0 4 := fun t => c257 h h1 t h5 _x33 h8 h3
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : ¬ p false 0 3 := fun t => c17407 h h10 t _x2
  have h13 : ¬ p false 1 4 := fun t => c430 h _x6 _x2 h0 t h6 h11
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  exact c239 h h1 h14 _x33 h5 h15 h3
theorem c18521 (_x8 : ¬ p false 1 3) (_x6 : ¬ p false 0 6) (_x27 : p true 0 6) (_x12 : ¬ p false 2 3) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 3 5 := fun t => c855 h h2 _x31 t h3 _x34 h1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h8 : ¬ p true 5 6 := fun t => c793 h _x31 h7 h3 _x34 h1 t
  have h9 : ¬ p true 0 1 := fun t => c155 h _x27 t h7 h3 _x34 h1
  have h10 : ¬ p true 0 4 := fun t => c257 h _x27 t _x34 h3 h7 h2
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h14 : ¬ p false 0 3 := fun t => c17407 h h10 t _x2
  have h15 : ¬ p false 2 6 := fun t => c392 h h13 h12 h0 t h11 h6
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c1736 h h14 _x8 _x12 t _x6 _x11 h15 _x20)
  have h18 : ¬ p true 2 5 := fun t => c359 h _x27 h16 h3 t _x31 h2
  have h19 : ¬ p false 2 5 := fun t => c30 h h13 h12 h0 t h5 h17
  exact c14 h h19 h18
theorem c18522 (_x24 : p true 0 3) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p true 3 5 := fun t => c855 h _x32 _x31 t _x33 _x34 _x41
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 h3 h1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c479 h _x27 h5 _x34 t _x31 _x32
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p true 1 3 := fun t => c257 h _x27 h5 _x34 _x33 t _x32
  have h9 : ¬ p true 1 2 := fun t => c237 h h5 _x24 _x33 t _x32 _x41
  have h10 : ¬ p true 0 1 := fun t => c187 h _x24 t _x32 _x41 _x34 _x33
  have h11 : ¬ p true 1 4 := fun t => c239 h _x27 _x24 _x33 _x34 t _x32
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : ¬ p false 3 4 := fun t => c40 h _x2 h12 _x8 t h1 h7
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c569 h t _x24 h14 _x41 _x32 _x31
  have h16 : ¬ p true 4 5 := fun t => c567 h _x27 _x24 h14 t _x31 _x32
  exact c1361 h h10 h9 h8 h11 h15 h6 h2 h16
theorem c18523 (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c2020 h _x16 t _x4 _x9 _x11 _x13 _x6 _x8 _x3 _x5 h0)
  have h2 : ¬ p false 5 6 := fun t => c312 h _x5 _x2 h0 _x8 h1 t
  have h3 : ¬ p false 2 6 := fun t => c270 h _x5 _x1 h0 t h1 _x17
  exact c1835 h _x4 _x9 _x13 _x16 _x6 _x11 h3 h2
theorem c18524 (_x1 : p false 0 1) (_x24 : ¬ p true 0 3) (_x8 : p false 1 3) (_x6 : ¬ p false 0 6) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x33 : p true 2 3) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p false 1 4 := fun t => c76 h h3 _x2 h0 t h1 h2
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 h2 h1
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c479 h _x27 h9 h7 t _x31 h6
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : ¬ p true 1 3 := fun t => c257 h _x27 h9 h7 _x33 t h6
  have h13 : ¬ p false 3 4 := fun t => c32 h h3 _x1 h0 h11 h1 t
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c261 h _x27 h9 h14 _x33 t h6
  have h16 : ¬ p true 0 2 := fun t => c207 h _x27 t _x33 h14 h5 h6
  have h17 : ¬ p false 0 5 := fun t => c18523 h t h13 _x1 h4 h3 h8 _x8 _x6 h2 _x11 _x13 _x2
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c481 h h18 h9 h7 t h6 _x31
  have h20 : ¬ p true 3 6 := fun t => c601 h h18 h9 h14 t h6 _x31
  exact c1449 h h16 h15 h10 h19 _x24 h12 _x38 h20
theorem c18525 (_x37 : p true 3 4) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x29 : ¬ p true 1 3) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x38 : ¬ p true 3 5) (_x33 : p true 2 3) (_x32 : p true 1 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c261 h _x27 _x25 _x37 _x33 t _x32
  have h1 : ¬ p true 0 2 := fun t => c207 h _x27 t _x33 _x37 _x30 _x32
  have h2 : ¬ p true 2 6 := fun t => c171 h _x27 _x22 _x30 _x37 _x33 t
  exact c1449 h h1 h0 _x35 h2 _x24 _x29 _x38 _x39
theorem c18526 (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 3 5 := fun t => c855 h h2 _x31 t h6 h4 h3
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c18518 h t h6 _x20 _x13 _x2 _x31)
  have h10 : ¬ p false 0 6 := fun t => c18520 h t h6 _x20 _x13 _x2 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c18521 h t h10 h9 _x12 h1 _x20 h4 _x2 _x31)
  have h12 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 h11 h8 h5
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c479 h h9 h13 h4 t _x31 h2
  have h15 : ¬ p true 1 3 := fun t => c257 h h9 h13 h4 h6 t h2
  have h16 : ¬ p true 0 3 := fun t => c18522 h t h11 h9 h6 h2 h3 h4 _x2 _x31
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c76 h h17 _x2 h0 t h5 h8
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p false 0 1 := fun t => c18524 h t h16 h11 h10 h9 h7 h6 h1 _x13 _x2 _x31
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c167 h h9 h21 h19 h4 h6 t
  have h23 : ¬ p true 3 4 := fun t => c18525 h t h22 h21 h19 h16 h15 h14 h13 h9 h7 h6 h2
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h25 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 h11 h24 h5
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c5 h h25 t)
  have h27 : ¬ p true 1 2 := fun t => c491 h h9 h26 _x31 t h4 h3
  have h28 : ¬ p true 2 6 := fun t => c481 h h26 h13 h4 t h2 _x31
  have h29 : ¬ p true 0 2 := fun t => c449 h h26 t h4 h3 h2 _x31
  exact c8047 h h29 h27 h16 h28 h23 h9 h7 h2 h22 h26 h19
theorem c18527 (_x33 : p true 2 3) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 3 5 := fun t => c855 h h2 _x31 t _x33 h4 h3
  have h7 : ¬ p false 0 6 := fun t => c18520 h t _x33 _x20 _x13 _x2 _x31
  have h8 : ¬ p true 0 3 := fun t => c18522 h t _x8 _x27 _x33 h2 h3 h4 _x2 _x31
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h11 : ¬ p false 0 1 := fun t => c18524 h t h8 _x8 h7 _x27 h6 _x33 h1 _x13 _x2 _x31
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h10 _x2)
  have h13 : ¬ p false 1 4 := fun t => c76 h h10 _x2 h0 t h5 h9
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h15 : ¬ p true 2 5 := fun t => c479 h _x27 h12 h4 t _x31 h2
  have h16 : ¬ p true 1 3 := fun t => c257 h _x27 h12 h4 _x33 t h2
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h18 : ¬ p true 3 6 := fun t => c167 h _x27 h14 h17 h4 _x33 t
  have h19 : ¬ p true 3 4 := fun t => c18525 h t h18 h14 h17 h8 h16 h15 h12 _x27 h6 _x33 h2
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 h20 h5
  have h22 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h23 : ¬ p true 1 2 := fun t => c491 h _x27 h22 _x31 t h4 h3
  have h24 : ¬ p true 2 6 := fun t => c481 h h22 h12 h4 t h2 _x31
  have h25 : ¬ p true 0 2 := fun t => c449 h h22 t h4 h3 h2 _x31
  exact c8047 h h25 h23 h8 h24 h19 _x27 h6 h2 h18 h22 h17
theorem c18528 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h2 _x2)
  have h4 : ¬ p true 2 5 := fun t => c479 h _x27 h3 _x34 t _x31 _x32
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c104 h h2 _x2 h5 h1 t _x8
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 _x16 h1
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c10284 h h9 t
  have h11 : ¬ p true 1 2 := fun t => c491 h _x27 h9 _x31 t _x34 _x41
  have h12 : ¬ p true 2 6 := fun t => c481 h h9 h3 _x34 t _x32 _x31
  have h13 : ¬ p true 0 2 := fun t => c449 h h9 t _x34 _x41 _x32 _x31
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : ¬ p false 5 6 := fun t => c668 h h2 _x2 h14 t h1 _x16
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c17844 h _x34 _x32 t _x27 h16 _x41 _x24 _x1 h13 h10 h12 _x31)
  have h18 : ¬ p true 3 6 := fun t => c535 h h3 _x22 _x31 h16 t h17
  exact c17860 h h16 h18 _x27 h11 _x34 h17 h7 _x24 _x22 h13 h10 h12
theorem c18529 (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 5 := fun t => c449 h t _x23 _x34 _x41 _x32 _x31
  have h1 : ¬ p true 5 6 := fun t => c417 h _x23 _x22 _x31 t _x41 _x34
  have h2 : ¬ p true 4 5 := fun t => c447 h _x27 _x23 _x34 t _x31 _x32
  exact c12348 h h1 _x33 _x32 _x23 h2 h0 _x39 _x25 _x24 _x41 _x29
theorem c18530 (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c479 h _x27 _x25 _x34 t _x31 _x32
  have h1 : ¬ p true 0 2 := fun t => c18529 h t _x39 _x29 _x22 _x25 _x24 _x33 _x27 _x32 _x41 _x34 _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1449 h h1 _x28 h0 t _x24 _x29 _x38 _x39)
  have h3 : ¬ p true 0 5 := fun t => c481 h t _x25 _x34 h2 _x32 _x31
  have h4 : ¬ p true 5 6 := fun t => c415 h _x25 _x22 _x31 t h2 _x34
  have h5 : ¬ p true 4 5 := fun t => c411 h _x27 _x22 _x31 t _x34 h2
  exact c1703 h _x24 _x29 _x33 _x39 h3 h0 h5 h4
theorem c18531 (_x39 : p true 3 6) (_x16 : ¬ p false 3 4) (_x22 : p true 0 1) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 _x14 h2 t _x8
  have h4 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p true 0 5 := fun t => c601 h t h5 h1 _x39 h6 _x31
  have h8 : ¬ p true 5 6 := fun t => c535 h h5 _x22 _x31 t _x39 h1
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : ¬ p false 2 6 := fun t => c348 h h9 _x3 _x8 h0 t h10
  have h12 : ¬ p false 0 6 := fun t => c346 h t _x3 _x8 h0 _x14 h10
  have h13 : ¬ p false 3 6 := fun t => c312 h h9 _x2 h0 _x8 t h10
  exact c1836 h h4 h3 _x13 _x16 h12 _x11 h11 h13
theorem c18532 (_x29 : ¬ p true 1 3) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c527 h _x27 _x22 _x31 t _x37 _x41
  have h1 : ¬ p true 2 5 := fun t => c479 h _x27 _x25 _x34 t _x31 _x32
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c18530 h _x39 t _x29 h0 _x22 _x25 _x24 _x33 _x27 _x32 _x41 _x34 _x31)
  have h4 : ¬ p false 2 6 := fun t => c17936 h _x34 _x41 _x25 h2 _x27 h3 _x8 t _x31
  have h5 : ¬ p true 0 5 := fun t => c491 h _x27 t _x31 h3 _x34 _x41
  have h6 : ¬ p true 5 6 := fun t => c475 h _x27 _x25 _x34 h3 _x31 t
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h8 : ¬ p true 4 5 := fun t => c15014 h h7 _x41 _x22 _x25 h6 h5 t _x27 _x30 _x37 _x29 h3
  exact c1703 h _x24 _x29 _x33 _x39 h5 h1 h8 h6
theorem c18533 (_x16 : ¬ p false 3 4) (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h2 _x2)
  have h7 : ¬ p true 2 5 := fun t => c479 h _x27 h6 h5 t _x31 h4
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c104 h h2 _x2 h8 h1 t _x8
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c18527 h t _x8 _x27 _x20 _x13 _x2 _x31
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h14 : ¬ p true 3 6 := fun t => c18531 h t _x16 _x22 h8 h2 _x8 h3 _x13 _x2 _x31
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c18532 h t h14 h13 _x22 h10 h6 _x24 h11 _x8 _x27 h4 h12 h5 _x31)
  have h17 : ¬ p true 0 5 := fun t => c10284 h t h16
  have h18 : ¬ p true 5 6 := fun t => c595 h _x27 h6 h13 h16 _x31 t
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  exact c312 h h19 _x2 h0 _x8 h15 h20
theorem c18534 (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h3 _x2)
  have h5 : ¬ p true 2 5 := fun t => c479 h _x27 h4 h2 t _x31 h1
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c18533 h t _x22 _x24 _x8 _x27 _x20 _x13 _x2 _x31)
  have h10 : ¬ p false 0 1 := fun t => c40 h _x2 t _x8 h9 h8 h6
  exact c18528 h h9 h10 _x22 _x24 _x8 _x27 h1 h7 h2 _x2 _x31
theorem c18535 (_x29 : p true 1 3) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 2 5 := fun t => c479 h _x27 h2 h4 t _x31 h1
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 h0 h6 h3 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c599 h _x27 h2 h8 t _x31 h1
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 h6 h3 t _x8
  have h12 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : ¬ p true 5 6 := fun t => c595 h _x27 h2 h8 _x29 _x31 t
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c18523 h h15 h7 _x1 h11 _x3 h12 _x8 t h10 _x11 _x13 _x2)
  exact c346 h h17 _x3 _x8 h0 h6 h16
theorem c18536 (_x5 : p false 0 5) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c18523 h _x5 _x16 _x1 _x9 _x3 h1 _x8 t _x17 _x11 _x13 _x2)
  have h3 : ¬ p false 5 6 := fun t => c310 h h2 _x2 h0 _x8 _x17 t
  have h4 : ¬ p false 3 6 := fun t => c374 h h2 _x5 _x14 h0 _x8 t
  have h5 : ¬ p false 2 6 := fun t => c378 h h2 _x5 _x17 _x8 h0 t
  exact c12560 h h3 _x11 _x17 h4 h5 _x16 _x9 h1 _x2 _x1 _x8
theorem c18537 (_x24 : ¬ p true 0 3) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h6 _x2)
  have h8 : ¬ p true 2 5 := fun t => c479 h _x27 h7 h4 t _x31 h2
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c104 h h6 _x2 h9 h5 t _x8
  have h11 : ¬ p true 0 1 := fun t => c18534 h t _x24 _x8 _x27 _x20 _x13 _x2 _x31
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c32 h h6 h12 h0 h9 h5 t
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c599 h _x27 h7 h14 t _x31 h2
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : ¬ p true 1 3 := fun t => c18535 h t h12 h6 _x8 _x27 h1 _x13 _x2 _x31
  have h18 : ¬ p false 0 5 := fun t => c18536 h t h16 h13 h12 h10 h9 h6 _x8 h1 _x13 _x2
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c491 h _x27 h19 _x31 t h4 h3
  have h21 : ¬ p true 2 6 := fun t => c481 h h19 h7 h4 t h2 _x31
  have h22 : ¬ p true 0 2 := fun t => c449 h h19 t h4 h3 h2 _x31
  have h23 : ¬ p true 3 6 := fun t => c601 h h19 h7 h14 t h2 _x31
  exact c1449 h h22 h20 h8 h21 _x24 h17 h15 h23
theorem c18538 (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c18537 h t _x8 _x27 _x20 _x13 _x2 _x31)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h3 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 0 5 := fun t => c569 h t h1 h7 h5 h4 _x31
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c82 h h9 _x2 h2 _x8 t h6
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c563 h _x27 h1 h7 h11 _x31 t
  have h13 : ¬ p true 3 5 := fun t => c571 h _x27 h1 t _x31 h11 h5
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : ¬ p false 3 6 := fun t => c312 h h9 _x2 h0 _x8 t h14
  have h17 : ¬ p false 0 6 := fun t => c310 h t _x2 h0 _x8 h15 h14
  have h18 : ¬ p false 2 6 := fun t => c280 h _x2 _x1 _x8 h15 h14 t
  have h19 : ¬ p false 0 4 := fun t => c24 h t _x1 h0 h2 h15 h6
  exact c1836 h h19 h10 _x13 _x16 h17 h3 h18 h16
theorem c18539 (_x1 : p false 0 1) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c18537 h t _x8 _x27 _x20 _x13 _x2 _x31)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h3 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c18538 h t _x1 _x8 _x27 _x20 _x13 _x2 _x31)
  have h9 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 _x8 h8 h7 t
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c691 h _x27 h1 t h10 h6 h5
  have h12 : ¬ p true 0 4 := fun t => c479 h _x27 t h6 h10 _x31 h4
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  exact c24 h h14 _x1 h0 h2 h13 h7
theorem c18540 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x24 : p true 0 3) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p true 3 5 := fun t => c573 h h3 _x24 t _x31 h2 h1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 2 5 := fun t => c407 h _x27 h6 _x31 t _x34 h1
  have h8 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 _x16 h9
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c10284 h h11 t
  have h13 : ¬ p true 3 4 := fun t => c569 h h11 _x24 t h1 h2 _x31
  have h14 : ¬ p true 1 2 := fun t => c491 h _x27 h11 _x31 t _x34 h1
  have h15 : ¬ p true 2 6 := fun t => c481 h h11 h3 _x34 t h2 _x31
  have h16 : ¬ p true 0 2 := fun t => c449 h h11 t _x34 h1 h2 _x31
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c1447 h h16 h14 h7 h15 h12 h13 h4 t)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h19 : ¬ p true 1 4 := fun t => c583 h h11 _x24 h17 h1 t _x31
  have h20 : ¬ p false 5 6 := fun t => c788 h _x8 h0 h18 t h9 _x16
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : ¬ p false 0 3 := fun t => c76 h t _x2 h0 h21 h9 h5
  have h23 : ¬ p false 3 6 := fun t => c780 h h21 h0 h18 t h5 h9
  exact c1118 h _x1 h22 h8 h10 _x11 h23 _x20 h20
theorem c18541 (_x8 : p false 1 3) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : ¬ p true 2 3 := fun t => c18527 h t _x8 _x27 _x20 _x13 _x2 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c18537 h t _x8 _x27 _x20 _x13 _x2 _x31)
  have h7 : ¬ p false 0 1 := fun t => c18539 h t _x8 _x27 _x20 _x13 _x2 _x31
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h10 : ¬ p true 3 5 := fun t => c573 h h9 h6 t _x31 h2 h3
  have h11 : ¬ p false 3 4 := fun t => c18540 h t h7 h6 _x8 _x27 h1 _x20 h4 _x2 _x31
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c537 h h6 h8 _x31 t h3 h12
  have h14 : ¬ p true 2 6 := fun t => c181 h h6 h8 h2 t h4 h12
  have h15 : ¬ p true 0 5 := fun t => c569 h t h6 h12 h3 h2 _x31
  have h16 : ¬ p true 1 2 := fun t => c245 h _x27 h6 h12 h4 t h2
  have h17 : ¬ p true 4 5 := fun t => c567 h _x27 h6 h12 t _x31 h2
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c1553 h t h16 h5 h14 h15 h10 h17 h13)
  have h21 : ¬ p false 3 6 := fun t => c312 h h19 _x2 h0 _x8 t h18
  have h22 : ¬ p true 3 6 := fun t => c185 h h20 h8 h2 t h12 h4
  exact c18 h h21 h22
theorem c18542 (_x22 : p true 0 1) (_x37 : p true 3 4) (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c555 h _x27 _x24 _x29 _x31 t _x41
  have h1 : ¬ p true 1 2 := fun t => c227 h _x27 _x24 _x29 t _x34 _x41
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 2 3 := fun t => c155 h _x27 _x22 _x29 t _x34 _x41
  have h4 : ¬ p true 2 6 := fun t => c159 h _x27 _x22 _x29 _x37 _x34 t
  have h5 : ¬ p true 5 6 := fun t => c537 h _x24 _x22 _x31 t _x41 _x37
  have h6 : ¬ p true 3 5 := fun t => c527 h _x27 _x22 _x31 t _x37 _x41
  exact c1553 h _x23 h1 h3 h4 h2 h6 h0 h5
theorem c18543 (_x38 : ¬ p true 3 5) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x27 : p true 0 6) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 5 := fun t => c555 h _x27 _x24 _x29 _x31 t _x41
  have h2 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h3 : ¬ p true 1 2 := fun t => c227 h _x27 _x24 _x29 t _x34 _x41
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : ¬ p false 0 4 := fun t => c24 h t _x1 h0 _x12 h6 h5
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c257 h _x27 h8 _x34 t _x29 _x32
  have h10 : ¬ p true 2 6 := fun t => c233 h h8 _x24 _x29 _x32 t _x34
  have h11 : ¬ p true 5 6 := fun t => c557 h h8 _x24 _x29 _x31 t _x41
  exact c1553 h h2 h3 h9 h10 h4 _x38 h1 h11
theorem c18544 (_x16 : ¬ p false 3 4) (_x24 : p true 0 3) (_x8 : ¬ p false 1 3) (_x27 : p true 0 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 h1 h2
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : ¬ p true 0 1 := fun t => c18542 h t h7 h3 _x24 h2 _x27 _x41 _x34 _x31
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c18543 h t h9 _x24 h2 _x27 _x12 h1 _x41 _x34 _x31)
  have h11 : ¬ p true 0 4 := fun t => c573 h t _x24 h10 _x31 h1 _x41
  have h12 : ¬ p true 2 5 := fun t => c811 h h1 h2 h10 t _x34 _x41
  have h13 : ¬ p true 1 4 := fun t => c571 h _x27 _x24 h10 _x31 t _x41
  have h14 : ¬ p true 2 6 := fun t => c857 h h1 _x31 h10 h7 _x34 t
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h16 : ¬ p false 0 3 := fun t => c17407 h h11 t _x2
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h20 : ¬ p false 3 5 := fun t => c24 h h15 h9 h0 _x12 t h6
  have h21 : ¬ p false 0 6 := fun t => c498 h t h5 h6 h18 h0 h19
  have h22 : ¬ p false 5 6 := fun t => c468 h h5 h15 h18 h0 h19 t
  exact c2056 h h22 h16 _x16 h20 _x8 h21 _x11 h9 h5 h18 h17
theorem c18545 (_x24 : p true 0 3) (_x8 : ¬ p false 1 3) (_x27 : p true 0 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 1 2 := fun t => c227 h _x27 _x24 h1 t _x34 _x41
  have h7 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 h4 h1
  have h8 : ¬ p true 4 5 := fun t => c555 h _x27 _x24 h1 _x31 t _x41
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c18544 h t _x24 _x8 _x27 _x12 _x11 _x41 _x34 _x2 _x31)
  have h10 : ¬ p false 0 1 := fun t => c22 h h3 t h0 _x12 h9 h5
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h10)
  have h13 : ¬ p true 2 3 := fun t => c155 h _x27 h11 h1 t _x34 _x41
  have h14 : ¬ p true 3 5 := fun t => c573 h h12 _x24 t _x31 h4 _x41
  have h15 : ¬ p true 2 6 := fun t => c233 h h12 _x24 h1 h4 t _x34
  have h16 : ¬ p true 5 6 := fun t => c557 h h12 _x24 h1 _x31 t _x41
  exact c1553 h h7 h6 h13 h15 h2 h14 h8 h16
theorem c18546 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x8 : ¬ p false 1 3) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c114 h h3 _x3 _x12 h0 t _x19
  have h5 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h0 t _x19 _x16
  have h6 : ¬ p false 3 6 := fun t => c658 h h3 _x2 _x15 t _x16 _x19
  have h7 : ¬ p false 0 6 := fun t => c740 h t h3 _x19 _x16 _x12 _x15
  have h8 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t _x19 _x16
  exact c1368 h _x1 _x8 h4 h5 h7 h6 _x20 h8
theorem c18547 (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p false 1 3 := fun t => c18541 h t _x27 _x20 _x13 _x2 _x31
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h9 : ¬ p true 0 3 := fun t => c18545 h t h3 _x27 h8 h5 h7 h2 _x2 _x31
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h10 _x2)
  have h12 : ¬ p true 2 3 := fun t => c257 h _x27 h11 h2 t h4 h6
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h17 : ¬ p false 3 4 := fun t => c18546 h t h16 _x1 h10 h3 h8 _x20 _x2 h15
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c595 h _x27 h11 h18 h4 _x31 t
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c680 h t h10 h8 h16 h20 h15
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c1270 h _x1 h3 t h5 h21 _x13 h17 _x20)
  have h23 : ¬ p false 3 6 := fun t => c368 h h14 h10 t h16 h0 h22
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h25 : ¬ p true 4 5 := fun t => c531 h _x27 h1 _x31 t h18 h24
  have h26 : ¬ p true 1 2 := fun t => c255 h _x27 h11 h2 t h4 h24
  have h27 : p true 0 2 := Classical.byContradiction (fun t => c11167 h h25 h19 h12 t _x36 h24 h11 h7 h1 h26 h4)
  exact c215 h _x27 h27 h2 h18 h4 h6
theorem c18548 (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : ¬ p false 1 3 := fun t => c18541 h t _x27 _x20 _x13 _x2 _x31
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h7 : ¬ p true 0 3 := fun t => c18545 h t h1 _x27 h6 h3 h5 h0 _x2 _x31
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h8 _x2)
  have h10 : ¬ p true 2 3 := fun t => c257 h _x27 h9 h0 t h2 h4
  have h11 : ¬ p true 2 5 := fun t => c479 h _x27 h9 h0 t _x31 h4
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c18547 h t _x1 _x27 _x20 _x13 _x2 _x31)
  have h15 : ¬ p true 3 4 := fun t => c159 h _x27 h13 h2 t h0 h14
  have h16 : ¬ p true 3 6 := fun t => c163 h h9 h13 h2 t h14 h0
  have h17 : ¬ p true 5 6 := fun t => c415 h h9 h13 _x31 t h14 h0
  have h18 : ¬ p true 4 5 := fun t => c411 h _x27 h13 _x31 t h0 h14
  exact c1693 h h7 h10 h15 h16 h12 h11 h18 h17
theorem c18549 (_x27 : p true 0 6) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h2 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p false 1 3 := fun t => c18541 h t _x27 _x20 _x13 _x2 _x31
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p true 0 3 := fun t => c18545 h t h7 _x27 h1 h2 h4 h5 _x2 _x31
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h12 _x2)
  have h14 : ¬ p false 1 4 := fun t => c114 h h10 h12 h1 h0 t h6
  have h15 : ¬ p true 2 5 := fun t => c479 h _x27 h13 h5 t _x31 h3
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c13058 h h14 _x13 h8 t)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c18548 h t _x27 _x20 _x13 _x2 _x31)
  have h19 : ¬ p false 3 4 := fun t => c22 h h10 h18 h0 h1 t h6
  have h20 : ¬ p false 0 4 := fun t => c4881 h t h12 h18 _x2
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : ¬ p true 5 6 := fun t => c595 h _x27 h13 h21 h8 _x31 t
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h24 : ¬ p false 0 6 := fun t => c262 h t h18 h0 h1 h16 h23
  have h25 : ¬ p false 2 6 := fun t => c272 h h12 h18 h0 t h23 h16
  have h26 : ¬ p false 3 6 := fun t => c268 h h12 h18 h0 h17 h23 t
  exact c1836 h h20 h14 _x13 h19 h24 h2 h25 h26
theorem c18550 (_x29 : p true 1 3) (_x1 : p false 0 1) (_x27 : ¬ p true 0 6) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t h4 _x2)
  have h8 : ¬ p false 1 4 := fun t => c114 h h6 h4 _x12 h0 t h2
  have h9 : ¬ p false 5 6 := fun t => c262 h h1 _x1 h0 _x12 h5 t
  have h10 : ¬ p false 3 4 := fun t => c22 h h6 _x1 h0 _x12 t h2
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : ¬ p true 2 5 := fun t => c803 h _x32 _x29 h13 _x34 t h12
  have h15 : ¬ p true 3 6 := fun t => c13366 h _x34 t h7 h12 h13 h11 _x29 _x31 _x27 h14
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  exact c266 h h1 _x1 h0 h16 h5 h17
theorem c18551 (_x35 : ¬ p true 2 5) (_x9 : ¬ p false 1 4) (_x26 : ¬ p true 0 5) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x33 : ¬ p true 2 3) (_x27 : ¬ p true 0 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p false 3 4 := fun t => c22 h h3 _x1 h0 _x12 t h2
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h9 : ¬ p false 0 4 := fun t => c36 h t _x1 _x8 _x12 h8 h2
  have h10 : ¬ p false 3 6 := fun t => c374 h h5 h3 h8 h0 _x8 t
  have h11 : ¬ p false 5 6 := fun t => c274 h h5 _x1 _x8 _x12 h8 t
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c1832 h h9 _x9 _x13 h4 _x11 t h10 h11)
  have h14 : ¬ p true 0 3 := fun t => c585 h _x25 t h12 _x42 _x31 h1
  have h15 : ¬ p true 0 1 := fun t => c535 h _x25 t _x31 _x42 h12 _x37
  have h16 : ¬ p true 1 2 := fun t => c757 h _x31 t h7 _x37 h12 _x42
  have h17 : ¬ p false 3 5 := fun t => c278 h h5 _x1 _x8 t h8 h13
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c949 h h15 h14 _x26 _x27 h16 _x33 _x35 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  exact c857 h h6 _x31 h19 _x37 h7 h18
theorem c18552 (_x26 : ¬ p true 0 5) (_x37 : p true 3 4) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h5 : ¬ p true 0 6 := fun t => c18549 h t _x20 _x13 _x2 _x31
  have h6 : ¬ p true 1 3 := fun t => c18550 h t _x1 h5 h4 h3 h1 _x2 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p true 2 3 := fun t => c18518 h h5 t _x20 _x13 _x2 _x31
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h13 : ¬ p false 1 4 := fun t => c82 h h12 _x2 h4 h7 t h11
  have h14 : ¬ p false 3 4 := fun t => c22 h h12 _x1 h0 h4 t h11
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c18551 h t h13 _x26 _x37 _x42 _x25 h7 _x1 h8 h5 h4 h2 _x13 _x31)
  have h16 : ¬ p true 0 2 := fun t => c453 h _x25 t h15 _x31 h3 h10
  have h17 : ¬ p true 0 1 := fun t => c427 h _x25 t h3 _x42 h15 h1
  have h18 : ¬ p true 3 6 := fun t => c853 h h3 _x31 h15 h1 _x37 t
  have h19 : ¬ p true 0 3 := fun t => c18076 h h10 _x25 h5 h17 h18 _x37 t h3 h15 h16 h6 _x31
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c999 h h17 h16 _x26 h5 h6 h8 t h18)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h23 : ¬ p false 5 6 := fun t => c264 h h12 _x1 h0 h4 h20 t
  have h24 : ¬ p false 2 5 := fun t => c374 h h9 h12 t h0 h7 h20
  have h25 : ¬ p false 1 5 := fun t => c370 h h9 h12 t h0 h4 h20
  have h26 : ¬ p false 0 4 := fun t => c4881 h t h22 _x1 _x2
  have h27 : p false 3 5 := Classical.byContradiction (fun t => c1772 h h26 h13 h14 _x20 h25 h24 t h23)
  have h28 : p false 2 6 := Classical.byContradiction (fun t => c4960 h h21 _x20 h24 t h22 _x2 _x1)
  exact c378 h h9 h12 h27 h7 h0 h28
theorem c18553 (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c17796 h _x12 _x18 _x6 _x20 _x1 t _x2 _x8 _x15
  have h2 : ¬ p false 1 4 := fun t => c82 h _x5 _x2 _x12 _x8 t _x19
  have h3 : ¬ p false 5 6 := fun t => c276 h _x5 _x1 _x8 _x12 _x15 t
  have h4 : ¬ p false 3 5 := fun t => c270 h _x5 _x1 h0 _x15 _x18 t
  have h5 : ¬ p false 1 5 := fun t => c372 h _x6 _x5 t _x8 _x12 _x15
  exact c1772 h _x4 h2 _x16 _x20 h5 h1 h4 h3
theorem c18554 (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x12 : p false 2 3) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c17796 h _x12 _x18 _x6 _x20 _x1 t _x2 _x8 _x15
  have h2 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h3 : ¬ p false 0 5 := fun t => c18553 h t _x16 h2 _x18 _x15 _x8 _x1 _x6 _x12 _x20 _x2 _x19
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c2151 h h1 t h3 _x13 _x16 h0 _x20 h2 _x6 _x2 _x8)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c18045 h h3 _x6 t _x16 _x3 h1 _x2 _x8 _x15)
  have h6 : ¬ p false 5 6 := fun t => c344 h _x3 _x2 _x15 t h4 _x8
  exact c12623 h _x15 _x13 h6 h1 h5 _x12 h2 h4 _x1 _x20 _x8 _x6
theorem c18555 (_x37 : p true 3 4) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h5 : ¬ p true 0 6 := fun t => c18549 h t _x20 _x13 _x2 _x31
  have h6 : ¬ p true 1 3 := fun t => c18550 h t _x1 h5 h4 h3 h1 _x2 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c18552 h t _x37 _x42 _x25 _x1 _x20 _x13 _x2 _x31)
  have h12 : ¬ p true 0 3 := fun t => c569 h h11 t _x37 h9 h3 _x31
  have h13 : ¬ p true 2 6 := fun t => c481 h h11 _x25 h1 t h3 _x31
  have h14 : ¬ p true 3 6 := fun t => c601 h h11 _x25 _x37 t h3 _x31
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h18 : ¬ p false 0 4 := fun t => c4881 h t h15 _x1 _x2
  have h19 : ¬ p false 2 5 := fun t => c17796 h h4 h17 h8 _x20 _x1 t _x2 h7 h16
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c18554 h t h17 h16 h15 h7 _x1 h8 h4 _x20 _x13 _x2 h10)
  have h21 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 h7 h20 h10
  have h22 : ¬ p false 1 4 := fun t => c242 h h8 h15 h20 t h0 h16
  have h23 : ¬ p false 5 6 := fun t => c788 h h7 h0 h16 t h10 h20
  exact c17914 h h21 _x1 h23 h22 _x13 _x20 h8 h18 h20 h19 h7 h16
theorem c18556 (_x16 : p false 3 4) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h5 : ¬ p true 0 6 := fun t => c18549 h t _x20 _x13 _x2 _x31
  have h6 : ¬ p true 1 3 := fun t => c18550 h t _x1 h5 h4 h3 h1 _x2 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 h7 _x16 h9
  have h11 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h7 _x16 h9 t
  have h12 : ¬ p false 5 6 := fun t => c622 h h8 _x2 h4 _x16 h9 t
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h14 : ¬ p true 2 6 := fun t => c481 h h13 _x25 h1 t h3 _x31
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c258 h h8 t _x16 h7 h0 h15
  have h17 : ¬ p false 1 4 := fun t => c170 h h8 _x1 t _x16 h4 h15
  exact c17914 h h10 _x1 h12 h17 _x13 _x20 h8 h16 _x16 h11 h7 h15
theorem c18557 (_x25 : p true 0 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h5 : ¬ p true 0 6 := fun t => c18549 h t _x20 _x13 _x2 _x31
  have h6 : ¬ p true 1 3 := fun t => c18550 h t _x1 h5 h4 h3 h1 _x2 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p false 3 4 := fun t => c18556 h t _x25 _x1 _x20 _x13 _x2 _x31
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c18555 h h11 t _x25 _x1 _x20 _x13 _x2 _x31
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c310 h h8 _x2 h0 h7 t h13
  have h15 : ¬ p false 1 4 := fun t => c430 h h8 _x2 h0 t h9 h13
  have h16 : ¬ p false 2 5 := fun t => c274 h h8 _x1 h7 h4 t h13
  have h17 : ¬ p false 1 5 := fun t => c322 h h8 _x2 h4 h7 t h13
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c1766 h h15 _x13 h10 _x20 t h17 h16 h14)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c12544 h h18 h16 t _x25 _x2 _x1 _x20)
  exact c276 h h19 _x1 h7 h4 h20 h13
theorem c18558 (_x16 : ¬ p false 3 4) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x14 : ¬ p false 2 5) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x27 : ¬ p true 0 6) (_x32 : p true 1 6) (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 2 6 := fun t => c857 h _x32 _x31 _x38 h2 _x34 t
  have h4 : ¬ p true 1 2 := fun t => c767 h _x32 t h0 _x38 h2 h1
  have h5 : ¬ p true 0 1 := fun t => c61 h _x24 t _x31 h0 _x34 h2
  have h6 : ¬ p true 3 6 := fun t => c853 h _x32 _x31 h0 _x34 h2 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h8 : ¬ p true 0 2 := fun t => c17486 h _x24 h4 h2 h0 _x38 h6 _x34 t _x29 h3 _x31
  exact c18075 h _x20 _x27 h5 h6 _x16 _x1 _x24 _x32 _x14 h8 _x29 h7 _x31
theorem c18559 (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c18549 h t _x20 _x13 _x2 _x31
  have h2 : ¬ p true 2 3 := fun t => c18518 h h1 t _x20 _x13 _x2 _x31
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h5 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p true 1 3 := fun t => c18550 h t _x1 h1 h4 h6 h8 _x2 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : ¬ p true 0 4 := fun t => c18557 h t _x1 _x20 _x13 _x2 _x31
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c17407 h h12 t _x2
  have h15 : ¬ p false 3 5 := fun t => c72 h h13 _x2 h0 h11 t h9
  have h16 : ¬ p false 1 5 := fun t => c84 h h13 _x2 h4 h11 t h9
  have h17 : ¬ p false 2 5 := fun t => c36 h h13 _x1 h11 h4 t h9
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c18558 h t h19 h18 h17 h10 _x1 h1 h6 _x20 h8 _x31)
  have h22 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 h11 h21 h9
  have h23 : ¬ p false 2 6 := fun t => c258 h h3 h13 h21 h11 h0 t
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h22 t)
  have h25 : ¬ p true 0 1 := fun t => c16208 h _x2 h15 h3 h5 h16 h11 h23 h17 h12 t
  have h26 : ¬ p true 3 4 := fun t => c569 h h24 h18 t h7 h6 _x31
  have h27 : ¬ p true 0 2 := fun t => c449 h h24 t h8 h7 h6 _x31
  have h28 : ¬ p true 3 6 := fun t => c703 h h24 h18 t h7 h8 h20
  exact c1005 h h25 h27 h12 h1 h10 h2 h26 h28
theorem c18560 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 5 6 := fun t => c622 h h2 _x2 _x12 _x16 h4 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c427 h h0 h1 h3 h6 t _x34
  have h8 : ¬ p true 2 6 := fun t => c415 h h0 h1 _x31 h6 t _x34
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : ¬ p false 3 6 := fun t => c650 h h2 _x2 h9 h4 _x16 t
  have h12 : ¬ p false 0 5 := fun t => c740 h h2 t h4 _x16 _x12 h10
  have h13 : ¬ p false 0 3 := fun t => c686 h h2 t _x16 h4 h9 h10
  have h14 : ¬ p true 1 3 := fun t => c11931 h h13 _x27 t
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c1118 h _x1 h13 t h12 _x11 h11 _x20 h5)
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  exact c17144 h h15 h16 _x1
theorem c18561 (_x24 : p true 0 3) (_x8 : p false 1 3) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x6 : p false 0 6) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 5 := fun t => c573 h _x25 _x24 t _x31 _x32 _x41
  have h2 : ¬ p true 5 6 := fun t => c537 h _x24 _x22 _x31 t _x41 _x37
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  exact c310 h _x6 _x2 h0 _x8 h3 h4
theorem c18562 (_x8 : p false 1 3) (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h4 : ¬ p true 0 6 := fun t => c18549 h t _x20 _x13 _x2 _x31
  have h5 : ¬ p false 0 1 := fun t => c18559 h t _x20 _x13 _x2 _x31
  have h6 : ¬ p false 3 4 := fun t => c18560 h t h5 h4 h3 h2 _x20 h1 _x2 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : ¬ p true 0 3 := fun t => c18561 h t _x8 h7 h8 h9 h10 h11 h12 _x2 _x31
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c346 h h10 h14 _x8 h0 _x14 t
  have h16 : ¬ p true 3 6 := fun t => c18531 h t h6 h9 _x14 h14 _x8 h2 _x13 _x2 _x31
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : ¬ p true 2 5 := fun t => c427 h h8 h9 h11 h17 t h1
  have h20 : ¬ p true 2 6 := fun t => c415 h h8 h9 _x31 h17 t h1
  have h21 : ¬ p true 0 2 := fun t => c417 h t h9 _x31 h17 h12 h1
  have h22 : ¬ p true 3 5 := fun t => c547 h h8 h9 h11 h17 t h7
  have h23 : ¬ p false 0 5 := fun t => c374 h h10 t _x14 h0 _x8 h18
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h25 : ¬ p true 1 3 := fun t => c10284 h h24 t
  have h26 : ¬ p true 1 2 := fun t => c13334 h t h11 h1 h12 h17 _x31 h24 h7
  exact c1449 h h21 h26 h19 h20 h13 h25 h22 h16
theorem c18563 (_x42 : p true 5 6) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x6 : p false 0 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p true 2 6 := fun t => c415 h _x25 _x22 _x31 _x42 t _x34
  have h3 : ¬ p true 3 6 := fun t => c535 h _x25 _x22 _x31 _x42 t _x37
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  exact c13356 h _x17 h1 h5 _x3 h0 h4 _x2 _x6 _x5
theorem c18564 (_x14 : p false 2 5) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h4 : ¬ p true 0 6 := fun t => c18549 h t _x20 _x13 _x2 _x31
  have h5 : ¬ p false 0 1 := fun t => c18559 h t _x20 _x13 _x2 _x31
  have h6 : ¬ p false 3 4 := fun t => c18560 h t h5 h4 h3 h2 _x20 h1 _x2 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p false 1 3 := fun t => c18562 h t _x14 _x20 _x13 _x2 _x31
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t h13
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h4 h13)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h4 h13)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h18 : ¬ p true 5 6 := fun t => c18563 h t h17 h16 h15 h7 h8 h9 h10 h1 _x2 _x31
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c354 h h10 h15 h3 h0 t h19
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c1270 h h5 h12 h20 h2 t _x13 h6 _x20)
  have h22 : ¬ p false 2 6 := fun t => c680 h h21 h15 h3 t h19 h11
  have h23 : ¬ p false 3 6 := fun t => c722 h h10 h21 h11 _x14 h3 t
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  exact c163 h h8 h9 h13 h25 h24 h1
theorem c18565 (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p false 1 6 := fun t => c18513 h t _x20 _x13 _x2 _x31
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c18526 h t _x20 _x13 _x2 _x31)
  have h7 : ¬ p true 0 6 := fun t => c18549 h t _x20 _x13 _x2 _x31
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 0 1 := fun t => c18559 h t _x20 _x13 _x2 _x31
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h9)
  have h12 : ¬ p false 3 4 := fun t => c18560 h t h9 h7 h6 h4 _x20 h1 _x2 _x31
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 2 5 := fun t => c18564 h t _x20 _x13 _x2 _x31
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c61 h t h10 _x31 h15 h1 h13
  have h17 : ¬ p true 5 6 := fun t => c427 h h11 h10 h5 t h15 h1
  have h18 : ¬ p true 0 5 := fun t => c423 h t h10 h5 h3 h1 h15
  have h19 : ¬ p true 2 6 := fun t => c409 h h11 h10 _x31 h15 t h3
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h24 : ¬ p false 1 5 := fun t => c354 h h8 h20 h6 h0 t h21
  have h25 : ¬ p false 1 3 := fun t => c348 h h22 h20 t h0 h23 h21
  have h26 : ¬ p false 0 4 := fun t => c680 h t h20 h6 h23 h21 h2
  exact c1270 h h9 h25 h24 h4 h26 _x13 h12 _x20
theorem c18566 (_x15 : p false 2 6) (_x5 : p false 0 5) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 3 := fun t => c348 h _x5 _x3 t h0 _x15 _x21
  have h2 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 _x20 _x19 t
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  exact c13058 h _x9 _x13 h3 h2
theorem c18567 (_x5 : p false 0 5) (_x21 : p false 5 6) (_x6 : p false 0 6) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x37 : p true 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 1 4 := fun t => c430 h _x6 _x2 h0 t h1 _x21
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p false 1 6 := fun t => c438 h _x5 _x2 h0 t h4 h1
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c18566 h t _x5 h2 _x21 _x3 h4 _x13 _x2 h1
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c857 h h7 _x31 t _x37 h5 h9
  have h11 : ¬ p true 2 3 := fun t => c179 h h3 _x22 h7 h9 t _x37
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  exact c626 h _x6 _x2 h13 h12 h1 h4
theorem c18568 (_x21 : p false 5 6) (_x6 : p false 0 6) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 1 5 := fun t => c434 h _x6 _x2 h0 t h2 h1
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p false 1 4 := fun t => c430 h _x6 _x2 h0 t h2 _x21
  have h6 : ¬ p false 0 5 := fun t => c18567 h t _x21 _x6 _x22 _x3 h4 _x13 _x2 _x31
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h9
  have h11 : ¬ p false 2 5 := fun t => c346 h _x6 _x3 h9 h0 t _x21
  have h12 : ¬ p false 3 5 := fun t => c310 h _x6 _x2 h0 h9 t _x21
  exact c1786 h h10 h5 _x13 _x16 h6 h3 h11 h12
theorem c18569 (_x6 : p false 0 6) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p false 1 5 := fun t => c434 h _x6 _x2 h0 t h5 h3
  have h7 : ¬ p false 5 6 := fun t => c18568 h t _x6 _x22 _x3 _x16 _x13 _x2 _x31
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c415 h h1 _x22 _x31 h8 t h4
  have h10 : ¬ p true 3 6 := fun t => c535 h h1 _x22 _x31 h8 t h2
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 h11 h3 h5 t
  have h14 : ¬ p false 2 5 := fun t => c652 h _x3 _x2 t h5 h3 h12
  have h15 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 h0 t h3 h12
  have h16 : ¬ p true 1 3 := fun t => c13058 h h15 _x13 t h13
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c1782 h t h15 _x13 _x16 h6 h14 h13 h7)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  exact c18026 h h17 _x3 _x2 h18
theorem c18570 (_x42 : p true 5 6) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c18569 h t _x22 _x3 _x16 _x13 _x2 _x31
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p true 2 6 := fun t => c415 h h2 _x22 _x31 _x42 t h5
  have h8 : ¬ p true 3 6 := fun t => c535 h h2 _x22 _x31 _x42 t h3
  have h9 : ¬ p true 1 3 := fun t => c595 h h1 h2 h3 t _x31 _x42
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h13 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 h10 h4 h6 t
  have h14 : ¬ p false 2 5 := fun t => c652 h _x3 _x2 t h6 h4 h11
  have h15 : ¬ p false 1 6 := fun t => c18029 h _x16 _x13 h11 _x3 t h14 _x2 h12 h10
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  exact c547 h h2 _x22 h17 _x42 h16 h3
theorem c18571 (_x17 : ¬ p false 3 5) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c18569 h t _x22 _x3 _x16 _x13 _x2 _x31
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 1 3 := fun t => c6727 h _x17 h1 t
  have h10 : ¬ p true 2 3 := fun t => c63 h h3 _x22 _x31 h8 t h6
  have h11 : ¬ p true 1 6 := fun t => c599 h h2 h3 h4 h8 _x31 t
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h15 : ¬ p false 2 5 := fun t => c794 h h14 h12 h13 t h7 h5
  have h16 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 h14 h5 h7
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : ¬ p true 2 6 := fun t => c719 h h2 h3 h4 h8 h17 t
  have h20 : ¬ p true 3 6 := fun t => c733 h h2 h18 h17 h6 h4 t
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  exact c18029 h _x16 _x13 h22 _x3 h14 h15 _x2 h12 h21
theorem c18572 (_x22 : p true 0 1) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p false 0 6 := fun t => c18569 h t _x22 _x3 _x16 _x13 _x2 _x31
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c18570 h t _x22 _x3 _x16 _x13 _x2 _x31
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c18571 h t _x22 _x3 _x16 _x13 _x2 _x31)
  have h11 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t h5 h10
  have h12 : ¬ p false 2 6 := fun t => c664 h _x3 _x2 t h3 h5 h10
  have h13 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 h0 t h9 h10
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : ¬ p true 0 5 := fun t => c493 h h7 t _x31 h14 h4 h15
  have h18 : ¬ p true 2 3 := fun t => c179 h h1 _x22 h16 h15 t h2
  have h19 : ¬ p true 1 3 := fun t => c159 h h7 _x22 t h2 h4 h15
  have h20 : ¬ p true 2 5 := fun t => c471 h h7 h1 h14 _x31 t h15
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h19)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h25 : ¬ p false 3 6 := fun t => c630 h h21 _x2 h22 t h3 h5
  have h26 : ¬ p false 0 4 := fun t => c676 h t _x3 h22 h24 h9 h3
  exact c2020 h _x16 h25 h26 h11 h13 _x13 h6 h23 _x3 h21 h0
theorem c18573 (_x8 : p false 1 3) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t _x20 _x19 _x17
  have h2 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t _x19 _x17
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h4 : ¬ p false 0 6 := fun t => c506 h t _x1 _x8 _x17 _x19 _x20
  exact c18523 h _x5 _x16 _x1 h2 _x3 h3 _x8 h4 _x17 h1 _x13 _x2
theorem c18574 (_x6 : ¬ p false 0 6) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c1836 h _x4 _x9 _x13 _x16 _x6 _x11 _x15 t)
  have h5 : ¬ p true 2 5 := fun t => c471 h h3 _x25 h2 _x31 t h1
  have h6 : ¬ p false 2 5 := fun t => c268 h _x3 _x1 h0 t _x21 h4
  exact c14 h h6 h5
theorem c18575 (_x17 : p false 3 5) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 1 := fun t => c18572 h t _x3 _x16 _x13 _x2 _x31
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c4881 h t _x3 h2 _x2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t h8 _x17
  have h10 : ¬ p false 2 6 := fun t => c664 h _x3 _x2 t h6 h8 _x17
  have h11 : ¬ p false 1 6 := fun t => c544 h _x3 h2 t h6 h8 _x17
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : ¬ p true 0 5 := fun t => c481 h t h4 h7 h12 h13 _x31
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c18573 h t h15 _x17 h2 _x3 _x16 h6 _x13 _x2 h8
  have h17 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c805 h _x31 h17 h5 h7 h12 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c18574 h t h19 h11 h10 h9 h3 h2 h4 _x3 _x16 _x13 _x31)
  have h21 : ¬ p false 1 5 := fun t => c434 h h20 _x2 h0 t h8 h6
  have h22 : ¬ p false 2 5 := fun t => c386 h h20 h2 h0 t h8 h6
  have h23 : ¬ p false 2 3 := fun t => c626 h h20 _x2 t _x17 h8 h6
  exact c1162 h h16 h9 h21 h11 h23 _x13 h22 h10
theorem c18576 (_x32 : p true 1 6) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18575 h t _x3 _x16 _x13 _x2 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c18572 h t _x3 _x16 _x13 _x2 _x31
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c4881 h t _x3 h4 _x2
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : ¬ p true 2 6 := fun t => c857 h _x32 _x31 h2 h7 h9 t
  have h12 : ¬ p true 0 6 := fun t => c599 h t h6 h7 h2 _x31 _x32
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h12)
  have h15 : ¬ p true 1 3 := fun t => c11418 h h1 h12 t
  have h16 : ¬ p false 0 5 := fun t => c390 h t h4 h0 h13 h8 h10
  have h17 : ¬ p false 1 5 := fun t => c412 h _x2 h4 t h10 h8 h13
  have h18 : ¬ p false 2 5 := fun t => c386 h h14 h4 h0 t h10 h8
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c1786 h h5 t _x13 _x16 h16 h17 h18 h1)
  exact c224 h _x3 _x2 h13 h8 h20 h19
theorem c18577 (_x9 : p false 1 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x37 : p true 3 4) (_x20 : p false 4 6) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h4 : ¬ p false 3 6 := fun t => c196 h _x3 _x2 h0 _x9 _x20 t
  have h5 : ¬ p false 2 6 := fun t => c224 h _x3 _x2 t _x20 _x9 h2
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  exact c721 h _x26 h3 _x37 h6 h7 _x35
theorem c18578 (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 0 1 := fun t => c18572 h t _x3 _x16 _x13 _x2 _x31
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c4881 h t _x3 h5 _x2
  have h7 : ¬ p false 3 5 := fun t => c18575 h t _x3 _x16 _x13 _x2 _x31
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c18576 h t _x3 _x16 _x13 _x2 _x31
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 h10 h2 h3
  have h12 : ¬ p false 2 5 := fun t => c424 h _x2 h5 h10 h2 h3 t
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : ¬ p true 1 3 := fun t => c10284 h h13 t
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c18577 h t h14 h13 _x3 h1 h2 _x2
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1783 h h6 h17 _x13 _x16 h11 h12 h7 t)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1786 h h6 h17 _x13 _x16 h11 t h12 h7)
  have h20 : ¬ p false 2 6 := fun t => c344 h _x3 _x2 t h18 h19 h16
  have h21 : ¬ p false 3 6 := fun t => c316 h _x3 _x2 h0 h19 h18 t
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  exact c6094 h h3 h0 h22 h10 h18 h13 h23 h5 _x2 h8
theorem c18579 (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 2 3 := fun t => c121 h h3 h2 t h5 _x31 h4
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : ¬ p true 0 1 := fun t => c61 h h2 t _x31 h5 h9 h8
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h15 : ¬ p true 1 6 := fun t => c839 h t h4 h8 h12 h5 _x36
  have h16 : ¬ p true 3 6 := fun t => c833 h _x31 h4 h9 _x36 t h12
  have h17 : ¬ p true 5 6 := fun t => c697 h h3 h2 h12 t _x36 h9
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 h18 h13 h14
  have h22 : ¬ p false 1 5 := fun t => c296 h _x2 h11 t h20 h19 h7
  exact c1786 h _x4 _x9 _x13 _x16 h21 h22 _x14 _x17
theorem c18580 (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 0 1 := fun t => c61 h h2 t _x31 h7 h5 h3
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h10 : ¬ p true 2 6 := fun t => c18579 h t _x14 _x4 _x9 _x17 _x16 _x13 _x2 _x31
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c390 h t h9 h0 h11 h4 h6
  have h13 : ¬ p false 1 5 := fun t => c412 h _x2 h9 t h6 h4 h11
  exact c1786 h _x4 _x9 _x13 _x16 h12 h13 _x14 _x17
theorem c18581 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c13058 h _x9 _x13 t _x17
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c18580 h t _x4 _x9 _x17 _x16 _x13 _x2 _x31)
  have h12 : ¬ p false 3 6 := fun t => c772 h h2 h0 h11 h9 h7 t
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 0 6 := fun t => c591 h t h10 h3 _x31 h4 h13
  have h15 : ¬ p true 5 6 := fun t => c585 h h10 h6 h13 t _x31 h3
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 1 5 := fun t => c434 h h16 _x2 h0 t h9 h7
  have h19 : ¬ p false 0 1 := fun t => c386 h h16 t h0 h11 h9 h7
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h21 : ¬ p false 2 3 := fun t => c16619 h t h17 _x16 h5 h9 h12 h7 _x17 h2 h18 h11 h19
  have h22 : ¬ p true 2 3 := fun t => c63 h h10 h20 _x31 h4 t h8
  exact c12 h h21 h22
theorem c18582 (_x9 : ¬ p false 1 4) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 1 3 := fun t => c13058 h _x9 _x13 t _x17
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c18581 h t _x9 _x17 _x16 _x13 _x2 _x31)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h10 h9 t)
  have h12 : ¬ p false 3 6 := fun t => c192 h h10 _x2 h0 h9 t h4
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c833 h _x31 h7 h5 t h13 h1
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c390 h t h11 h0 h15 h4 h6
  have h17 : ¬ p false 2 3 := fun t => c17592 h h10 t h4 h9 h15
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  exact c119 h h18 h3 h19 h5 h7 _x31
theorem c18584 (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 0 5 := fun t => c390 h t _x1 h0 h9 h6 h8
  have h11 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 h0 h9 t h8
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c13187 h _x18 h10 _x2 h8 _x12 h11 t h9 h6 _x1 h3)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : ¬ p false 0 6 := fun t => c398 h t _x1 _x9 h8 h12 h9
  have h16 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t h6 h8 h12
  have h17 : ¬ p true 1 3 := fun t => c10284 h h13 t
  have h18 : ¬ p true 4 6 := fun t => c18501 h h1 h13 h17 h5 h4 t h7 _x2 _x31
  have h19 : ¬ p true 0 4 := fun t => c709 h h13 t h7 h1 h2 h14
  have h20 : ¬ p true 0 2 := fun t => c637 h h13 t h7 h5 h2 h14
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h23 : ¬ p true 2 5 := fun t => c733 h h21 h13 t h7 h5 h2
  have h24 : ¬ p true 4 5 := fun t => c567 h h21 h4 h5 t _x31 h22
  exact c9455 h h20 _x36 h13 h21 h2 h23 h19 _x31 h24 h18
theorem c18585 (_x36 : p true 2 6) (_x4 : p false 0 4) (_x38 : p true 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p true 1 6 := fun t => c857 h t _x31 _x38 h3 h5 _x36
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 h8 h4 h6
  have h10 : ¬ p false 5 6 := fun t => c440 h _x4 _x2 h0 h8 t h6
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  exact c685 h h11 h2 h3 h5 _x36 h12
theorem c18586 (_x1 : p false 0 1) (_x36 : ¬ p true 2 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 0 5 := fun t => c390 h t _x1 h0 h1 h2 h3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c10284 h h5 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 h0 h7 t h2
  have h9 : ¬ p false 2 3 := fun t => c17592 h _x4 t h2 h7 h1
  exact c18584 h _x36 h9 h8 _x1 _x4 _x9 _x16 _x13 _x2 _x31
theorem c18587 (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c18582 h t _x17 _x16 _x13 _x2 _x31)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : ¬ p true 2 6 := fun t => c18585 h t _x4 h2 _x16 _x13 _x2 _x31
  have h9 : ¬ p false 0 1 := fun t => c18586 h t h8 _x4 h1 _x16 _x13 _x2 _x31
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h9)
  have h12 : ¬ p false 1 3 := fun t => c17144 h _x4 t h9
  have h13 : ¬ p true 2 5 := fun t => c61 h h4 h10 _x31 t h7 h5
  have h14 : ¬ p true 2 3 := fun t => c63 h h11 h10 _x31 h2 t h7
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h12 t)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h15)
  exact c13311 h h1 h18 h0 h16 h6 h17 _x2
theorem c18588 (_x14 : p false 2 5) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x37 : p true 3 4) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 0 6 := fun t => c13311 h _x9 t h0 _x14 _x20 _x12 _x2
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c6727 h _x17 h3 t
  have h6 : ¬ p true 1 6 := fun t => c599 h h4 _x25 _x37 h1 _x31 t
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  exact c794 h h8 h7 _x12 _x14 h2 _x20
theorem c18589 (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c18587 h t _x17 _x16 _x13 _x2 _x31
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c18582 h t _x17 _x16 _x13 _x2 _x31)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : ¬ p false 2 5 := fun t => c18588 h t _x12 h1 h2 _x17 h6 h7 _x2 _x31
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c61 h h5 t _x31 h10 h8 h6
  have h12 : ¬ p true 1 3 := fun t => c113 h h1 h5 t _x31 h10 h8
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h15 : ¬ p false 3 6 := fun t => c176 h _x2 h13 h2 h7 t _x12
  have h16 : ¬ p false 0 6 := fun t => c202 h t _x2 _x12 h14 h2 h7
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  exact c711 h h18 h1 h8 h10 h3 h17
theorem c18590 (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 2 6 := fun t => c719 h _x27 _x25 _x37 _x38 _x35 t
  have h1 : ¬ p true 5 6 := fun t => c683 h _x27 _x24 _x37 _x34 _x35 t
  have h2 : ¬ p true 4 6 := fun t => c691 h _x27 _x24 _x38 _x35 _x34 t
  have h3 : ¬ p true 3 6 := fun t => c711 h _x27 _x25 _x34 _x35 _x38 t
  exact c1407 h _x22 _x28 _x29 _x30 h0 h3 h2 h1
theorem c18591 (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 1 := fun t => c63 h _x25 t _x31 _x38 _x33 _x34
  have h2 : ¬ p true 1 2 := fun t => c127 h _x25 _x24 _x38 _x31 t _x34
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 1 4 := fun t => c121 h _x25 _x24 _x33 _x35 _x31 t
  have h5 : ¬ p true 0 6 := fun t => c18590 h t h4 _x35 _x29 h1 h2 _x25 _x38 _x24 _x37 _x34
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c430 h h6 _x2 h0 _x9 h3 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c697 h _x25 _x24 _x38 h8 t _x34
  have h10 : ¬ p true 3 6 := fun t => c705 h _x25 _x24 t h8 _x35 _x34
  have h11 : ¬ p true 4 6 := fun t => c677 h _x25 _x24 _x33 _x35 h8 t
  exact c1411 h h1 h2 _x29 h4 h5 h9 h10 h11
theorem c18592 (_x14 : p false 2 5) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c404 h _x2 _x1 _x9 _x20 t _x14
  have h2 : ¬ p false 0 6 := fun t => c386 h t _x1 h0 _x14 _x19 _x20
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  exact c707 h h4 _x25 _x34 _x33 _x38 h3
theorem c18593 (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c18582 h t _x17 _x16 _x13 _x2 _x31)
  have h8 : ¬ p false 0 4 := fun t => c18587 h t _x17 _x16 _x13 _x2 _x31
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p false 2 3 := fun t => c18589 h t _x17 _x16 _x13 _x2 _x31
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c63 h h9 t _x31 h6 h11 h4
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c18592 h t h13 h11 h9 h7 h6 h3 h4 _x2 h5
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 1 3 := fun t => c113 h h9 h1 t _x31 h15 h4
  exact c18591 h h15 h16 h11 h9 h7 h6 h1 h2 h4 _x2 _x31
theorem c18594 (_x25 : p true 0 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 1 := fun t => c61 h _x24 t _x31 _x35 _x34 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 1 3 := fun t => c113 h _x25 _x24 t _x31 _x35 _x34
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c784 h h5 h0 t _x20 h3 _x17
  have h7 : ¬ p false 0 6 := fun t => c506 h t h2 h5 _x17 h3 _x20
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  exact c719 h h9 _x25 _x37 _x38 _x35 h8
theorem c18595 (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c18593 h t _x16 _x13 _x2 _x31)
  have h2 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 0 1 := fun t => c61 h h3 t _x31 h8 h6 h4
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p true 0 4 := fun t => c18594 h t h8 _x38 h1 h3 h4 h5 h6 _x31
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p true 2 6 := fun t => c18585 h t h12 _x38 _x16 _x13 _x2 _x31
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 5 6 := fun t => c392 h h12 h10 h0 h14 t h7
  exact c13368 h h15 h7 h5 h14 _x14 _x16 _x2 h12 h10 h0
theorem c18596 (_x25 : ¬ p true 0 4) (_x38 : p true 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c18595 h t _x38 _x16 _x13 _x2 _x31)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c18593 h t _x16 _x13 _x2 _x31)
  have h3 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h10 : ¬ p false 1 3 := fun t => c72 h h8 _x2 h0 t h2 h7
  have h11 : ¬ p true 2 6 := fun t => c18585 h t h8 _x38 _x16 _x13 _x2 _x31
  have h12 : ¬ p false 3 6 := fun t => c648 h h8 _x2 h1 h2 t h5
  have h13 : ¬ p false 5 6 := fun t => c388 h h8 h9 h0 h1 t h5
  have h14 : ¬ p false 0 6 := fun t => c386 h t h9 h0 h1 h7 h5
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h16 : ¬ p false 1 4 := fun t => c18586 h h9 h11 h8 t _x16 _x13 _x2 _x31
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h21 : ¬ p true 0 2 := fun t => c211 h h19 t h6 h20 h15 h17
  exact c16773 h h18 h21 h4 _x16 h14 h20 h15 h19
theorem c18597 (_x1 : p false 0 1) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 0 6 := fun t => c386 h t _x1 h0 _x14 h1 _x20
  have h3 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t _x20 h1 _x14
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  exact c599 h h4 _x25 _x37 _x38 _x31 h5
theorem c18598 (_x38 : p true 3 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c18593 h t _x16 _x13 _x2 _x31)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c18595 h t _x38 _x16 _x13 _x2 _x31)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c18596 h t _x38 _x16 _x13 _x2 _x31)
  have h8 : ¬ p false 0 1 := fun t => c18597 h t h7 h6 _x38 h2 h3 _x2 _x31
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c63 h h7 h9 _x31 _x38 t h4
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c626 h t _x2 h11 h1 h5 h3
  have h13 : ¬ p false 1 6 := fun t => c746 h t h0 h11 h1 h5 h3
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  exact c599 h h14 h7 h2 _x38 _x31 h15
theorem c18599 (_x32 : p true 1 6) (_x27 : p true 0 6) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x38 : ¬ p true 3 5) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p true 2 6 := fun t => c181 h _x24 _x22 _x32 t _x34 _x37
  have h3 : ¬ p true 4 5 := fun t => c567 h _x27 _x24 _x37 t _x31 _x32
  have h4 : ¬ p true 1 2 := fun t => c245 h _x27 _x24 _x37 _x34 t _x32
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h6 : ¬ p false 1 3 := fun t => c784 h t h0 h5 _x20 h1 _x17
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : ¬ p true 2 3 := fun t => c257 h _x27 _x25 _x34 t h7 _x32
  have h10 : ¬ p true 5 6 := fun t => c595 h _x27 _x25 _x37 h7 _x31 t
  have h11 : ¬ p true 0 2 := fun t => c215 h _x27 t _x34 _x37 h7 _x32
  exact c1553 h h11 h4 h9 h2 h8 _x38 h3 h10
theorem c18600 (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 5 := fun t => c18598 h t _x16 _x13 _x2 _x31
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c18593 h t _x16 _x13 _x2 _x31)
  have h4 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p true 1 6 := fun t => c18599 h t h10 h1 _x25 h2 h3 h5 h6 h7 h8 _x31
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 h12 h7 h9
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c10284 h h14 t
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c784 h h16 h0 t h7 h9 h3
  exact c17197 h _x2 h7 h17 _x6 h16 _x1
theorem c18601 (_x11 : p false 1 6) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 _x11 _x20 _x19
  have h2 : ¬ p false 1 3 := fun t => c334 h _x6 _x2 _x14 _x17 t _x11
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  exact c10284 h h3 h4
theorem c18602 (_x1 : ¬ p false 0 1) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 5 := fun t => c18598 h t _x16 _x13 _x2 _x31
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c18593 h t _x16 _x13 _x2 _x31)
  have h3 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c18600 h t _x1 _x25 _x16 _x13 _x2 _x31)
  have h11 : ¬ p false 1 6 := fun t => c18601 h t h10 _x14 h2 h6 _x2 h8
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c181 h h4 h9 h12 t h7 h5
  have h14 : ¬ p true 0 6 := fun t => c18599 h h12 t h9 _x25 h1 h2 h4 h5 h6 h7 _x31
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : ¬ p true 1 3 := fun t => c11931 h h3 h14 t
  have h17 : ¬ p false 1 3 := fun t => c784 h t h0 h15 h6 h8 h2
  exact c8 h h17 h16
theorem c18603 (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c18593 h t _x16 _x13 _x2 _x31)
  have h7 : ¬ p true 3 5 := fun t => c18598 h t _x16 _x13 _x2 _x31
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c18602 h t _x25 _x14 _x16 _x13 _x2 _x31)
  have h10 : ¬ p false 0 6 := fun t => c386 h t h9 h0 _x14 h8 h2
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p false 1 6 := fun t => c424 h _x2 h9 t h2 h8 _x14
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c18599 h h13 h11 t _x25 h7 h6 h5 h3 h2 h1 _x31
  have h15 : ¬ p true 4 5 := fun t => c567 h h11 h5 h3 t _x31 h13
  have h16 : ¬ p true 2 5 := fun t => c479 h h11 _x25 h1 t _x31 h13
  have h17 : ¬ p true 1 2 := fun t => c245 h h11 h5 h3 h1 t h13
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h19 : ¬ p false 2 6 := fun t => c784 h h18 h0 t h2 h8 h6
  have h20 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 h18 h6 h8
  have h21 : ¬ p false 3 6 := fun t => c772 h h18 h0 _x14 h8 h2 t
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c1836 h h20 t _x13 _x16 h10 h12 h19 h21)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h25 : ¬ p true 0 5 := fun t => c481 h t _x25 h1 h22 h13 _x31
  have h26 : ¬ p false 2 3 := fun t => c15175 h h23 t h22 _x2 h9 h8 h1 h11 h3 h18
  have h27 : ¬ p false 5 6 := fun t => c404 h _x2 h9 h23 h2 t _x14
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c1361 h h14 h17 _x29 t h25 h16 h7 h15)
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  have h30 : p true 5 6 := Classical.byContradiction (fun t => c21 h h27 t)
  exact c829 h _x31 h28 h1 h29 h24 h30
theorem c18604 (_x25 : p true 0 4) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 5 := fun t => c18598 h t _x16 _x13 _x2 _x31
  have h2 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c18602 h t _x25 _x14 _x16 _x13 _x2 _x31)
  have h9 : ¬ p false 0 6 := fun t => c386 h t h8 h0 _x14 h7 h5
  have h10 : ¬ p false 1 6 := fun t => c424 h _x2 h8 t h5 h7 _x14
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : ¬ p true 1 2 := fun t => c245 h h11 h3 h4 h6 t h12
  have h14 : ¬ p true 4 5 := fun t => c567 h h11 h3 h4 t _x31 h12
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c18603 h t _x25 _x14 _x16 _x13 _x2 _x31)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h15
  have h17 : ¬ p true 2 6 := fun t => c233 h _x25 h3 h15 h12 t h6
  have h18 : ¬ p true 2 3 := fun t => c257 h h11 _x25 h6 t h15 h12
  have h19 : ¬ p true 5 6 := fun t => c595 h h11 _x25 h4 h15 _x31 t
  have h20 : ¬ p true 0 2 := fun t => c215 h h11 t h6 h4 h15 h12
  exact c1553 h h20 h13 h18 h17 h16 h1 h14 h19
theorem c18605 (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c18593 h t _x16 _x13 _x2 _x31)
  have h2 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p true 0 4 := fun t => c18604 h t _x14 _x16 _x13 _x2 _x31
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h h5 t)
  have h8 : ¬ p false 1 3 := fun t => c72 h h6 _x2 h0 t h1 h4
  have h9 : ¬ p false 2 3 := fun t => c24 h h6 h7 h0 t h1 h4
  have h10 : ¬ p false 5 6 := fun t => c388 h h6 h7 h0 _x14 t h3
  have h11 : ¬ p false 0 6 := fun t => c386 h t h7 h0 _x14 h4 h3
  have h12 : ¬ p false 1 6 := fun t => c424 h _x2 h7 t h3 h4 _x14
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c1735 h h2 h8 h9 _x16 h11 h12 t h10)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h13
  have h16 : ¬ p false 0 5 := fun t => c390 h t h7 h0 h14 h3 h4
  exact c5 h h16 h15
theorem c18606 (_x29 : p true 1 3) (_x1 : p false 0 1) (_x35 : p true 2 5) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 2 6 := fun t => c18112 h _x29 _x3 _x35 t _x31
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  exact c390 h h4 _x1 h0 h5 _x20 h1
theorem c18607 (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h5 : ¬ p false 0 3 := fun t => c18578 h t _x16 _x13 _x2 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c18593 h t _x16 _x13 _x2 _x31)
  have h8 : ¬ p false 2 5 := fun t => c18605 h t _x16 _x13 _x2 _x31
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c61 h h6 t _x31 h9 h2 h4
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h12 : ¬ p true 1 3 := fun t => c18606 h t h11 h9 h5 h1 _x31
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c784 h h13 h0 t h1 h3 h7
  have h15 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 h13 h7 h3
  have h16 : ¬ p false 0 6 := fun t => c506 h t h11 h13 h7 h3 h1
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h20 : ¬ p true 1 4 := fun t => c471 h h19 h18 t _x31 h9 h17
  have h21 : ¬ p true 5 6 := fun t => c683 h h19 h6 h4 h2 h9 t
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : ¬ p false 2 3 := fun t => c56 h _x2 h11 h22 h3 h7 t
  have h25 : ¬ p false 0 5 := fun t => c432 h t _x2 h0 h22 h1 h23
  exact c912 h h5 h15 h25 h16 h24 _x13 h8 h14
theorem c18608 (_x25 : p true 0 4) (_x3 : ¬ p false 0 3) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c18607 h t _x13 _x2 _x31)
  have h4 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 _x8 h3 h2 t
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 h3 h6
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 _x8 h3 h6 t
  have h10 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 _x8 h3 h2
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h12 : ¬ p true 1 6 := fun t => c481 h h8 _x25 h11 h5 t _x31
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 h13 h2 h3 t
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c912 h _x3 t h7 h10 h14 _x13 h9 h4)
  have h16 : ¬ p false 3 5 := fun t => c72 h h15 _x2 h0 _x8 t h6
  have h17 : ¬ p false 5 6 := fun t => c440 h h15 _x2 h0 h13 t h6
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  exact c697 h _x25 h1 h18 h19 h5 h11
theorem c18609 (_x12 : p false 2 3) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : p false 0 1) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 h0 _x8 t _x20
  have h2 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 h0 _x8 t _x19
  have h3 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 _x8 _x16 _x19 t
  have h4 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 _x8 _x16 _x20
  have h5 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 _x8 _x16 _x20 t
  have h6 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 _x16 _x19
  have h7 : ¬ p false 1 6 := fun t => c188 h _x2 _x1 t _x20 _x16 _x12
  have h8 : ¬ p false 1 5 := fun t => c68 h _x2 _x1 t _x19 _x16 _x12
  exact c1886 h h6 h8 h3 h2 h4 h7 h5 h1
theorem c18610 (_x3 : ¬ p false 0 3) (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c18607 h t _x13 _x2 _x31)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h3 h2 h1 t
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h7 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 h3 h2 h6
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h3 h2 h6 t
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 h3 h2 h1
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h15 : ¬ p true 0 4 := fun t => c18608 h t _x3 h3 _x1 _x13 _x2 _x31
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c72 h h16 _x2 h0 h3 t h1
  have h18 : ¬ p false 3 6 := fun t => c192 h h16 _x2 h0 h3 t h6
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : ¬ p true 3 4 := fun t => c737 h h8 h12 h19 t h13 h10
  have h22 : ¬ p true 4 5 := fun t => c695 h h8 h14 h19 t h13 h10
  have h23 : ¬ p true 1 2 := fun t => c363 h h8 h14 h19 _x31 t h10
  have h24 : ¬ p true 4 6 := fun t => c691 h h8 h14 h19 h5 h13 t
  have h25 : ¬ p false 2 3 := fun t => c18609 h t h16 h3 _x1 h2 h6 _x2 h1
  have h26 : ¬ p true 0 1 := fun t => c289 h h14 t _x31 h5 h10 h20
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c1303 h h26 h23 _x29 t h15 h21 h22 h24)
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  exact c359 h h8 h14 h28 h5 _x31 h27
theorem c18611 (_x29 : ¬ p true 1 3) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c18607 h t _x13 _x2 _x31)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 h5 h1 h4
  have h7 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h5 h1 h2 t
  have h8 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 h5 h1 h2
  have h9 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h5 h1 h4 t
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h13 : ¬ p true 1 4 := fun t => c493 h h12 h10 _x31 t h3 h11
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c18610 h t _x29 _x1 _x13 _x2 _x31)
  have h16 : ¬ p false 1 5 := fun t => c80 h h15 _x2 h0 t h4 h1
  have h17 : ¬ p false 1 6 := fun t => c200 h h15 _x2 h0 t h2 h1
  have h18 : ¬ p false 3 5 := fun t => c76 h h15 _x2 h0 h14 h4 t
  have h19 : ¬ p false 3 6 := fun t => c196 h h15 _x2 h0 h14 h2 t
  exact c1886 h h6 h16 h9 h18 h8 h17 h7 h19
theorem c18612 (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c18611 h t _x1 _x13 _x2 _x31)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c438 h h5 _x2 h0 t h1 h2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c18607 h t _x13 _x2 _x31)
  have h9 : ¬ p false 2 3 := fun t => c22 h h5 _x1 h0 t h8 h2
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c11418 h _x17 t h3)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h3)
  have h14 : ¬ p true 0 4 := fun t => c257 h h12 t h11 h10 h3 h7
  have h15 : ¬ p false 2 5 := fun t => c386 h h13 _x1 h0 t h2 h1
  have h16 : ¬ p false 0 3 := fun t => c17407 h h14 t _x2
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  exact c18606 h h3 _x1 h17 h16 h1 _x31
theorem c18613 (_x3 : ¬ p false 0 3) (_x30 : p true 1 4) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x34 : p true 2 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c11931 h _x3 t _x29)
  exact c231 h h1 h0 _x29 _x30 _x34 _x36
theorem c18614 (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c18607 h t _x13 _x2 _x31)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c18611 h t _x1 _x13 _x2 _x31)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c22 h h7 _x1 h0 t h1 h4
  have h9 : ¬ p false 1 3 := fun t => c70 h h7 _x2 h0 t h1 h4
  have h10 : ¬ p false 1 6 := fun t => c438 h h7 _x2 h0 t h2 h4
  have h11 : ¬ p false 2 6 := fun t => c390 h h7 _x1 h0 t h2 h4
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c18612 h t _x1 _x13 _x2 _x31)
  have h14 : ¬ p false 1 4 := fun t => c74 h h7 _x2 h0 t h1 h13
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c18613 h t h15 h12 h5 h3)
  have h17 : ¬ p false 1 5 := fun t => c80 h h16 _x2 h0 t h4 h1
  have h18 : ¬ p false 2 5 := fun t => c32 h h16 _x1 h0 t h4 h1
  exact c1162 h h9 h14 h17 h10 h8 _x13 h18 h11
theorem c18615 (_x21 : p false 5 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h0 t _x19 _x16
  have h2 : ¬ p false 1 6 := fun t => c438 h _x5 _x2 h0 t _x20 _x19
  have h3 : ¬ p false 1 3 := fun t => c70 h _x5 _x2 h0 t _x16 _x19
  have h4 : ¬ p false 2 5 := fun t => c656 h _x3 _x2 t _x21 _x20 _x16
  have h5 : ¬ p false 2 6 := fun t => c668 h _x3 _x2 t _x21 _x19 _x16
  have h6 : ¬ p false 1 4 := fun t => c432 h _x5 _x2 h0 t _x20 _x21
  have h7 : ¬ p false 2 3 := fun t => c624 h _x5 _x2 t _x16 _x20 _x21
  exact c1162 h h3 h6 h1 h2 h7 _x13 h4 h5
theorem c18616 (_x3 : p false 0 3) (_x5 : p false 0 5) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 1 6 := fun t => c438 h _x5 _x2 h0 t h1 h2
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p false 0 1 := fun t => c18614 h t _x13 _x2 _x31
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c18607 h t _x13 _x2 _x31)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h10 : ¬ p false 5 6 := fun t => c18615 h t _x3 _x5 h8 h1 _x13 _x2 h2
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c415 h h6 h7 _x31 h11 t h9
  have h13 : ¬ p true 2 5 := fun t => c427 h h6 h7 h4 h11 t h9
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  exact c688 h _x5 _x3 h8 h1 h14 h15
theorem c18617 (_x29 : p true 1 3) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c18614 h t _x13 _x2 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h1)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c18607 h t _x13 _x2 _x31)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c438 h h8 _x2 h0 t h4 h6
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p false 0 3 := fun t => c18616 h t h8 _x13 _x2 _x31
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c11931 h h11 t _x29)
  have h14 : ¬ p true 2 6 := fun t => c233 h h2 h12 _x29 h10 t h5
  have h15 : ¬ p true 2 5 := fun t => c113 h h2 h12 _x29 _x31 t h5
  have h16 : ¬ p true 2 3 := fun t => c257 h h13 h2 h5 t _x29 h10
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : ¬ p false 3 5 := fun t => c662 h h8 _x2 h17 h4 h3 t
  have h21 : ¬ p false 0 6 := fun t => c730 h t h8 h18 h19 h3 h4
  exact c6727 h h20 h21 _x29
theorem c18618 (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h2 : ¬ p false 0 1 := fun t => c18614 h t _x13 _x2 _x31
  have h3 : ¬ p true 1 3 := fun t => c18617 h t _x13 _x2 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c18607 h t _x13 _x2 _x31)
  have h6 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 h4 h5 h1
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c17197 h _x2 h1 t h6 h4 h2)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h12 : ¬ p false 3 5 := fun t => c784 h h4 h0 h7 h1 h8 t
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c63 h h9 h11 _x31 h13 t h10
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c798 h t h4 h15 h7 h1 h8
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h18 : ¬ p false 5 6 := fun t => c788 h h4 h0 h7 t h8 h5
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c475 h h17 h9 h10 t _x31 h19
  have h21 : ¬ p true 2 6 := fun t => c415 h h9 h11 _x31 h19 t h10
  have h22 : ¬ p false 0 4 := fun t => c17144 h t h4 h2
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c1070 h h2 _x3 h22 h6 h16 t h12 h18)
  have h25 : ¬ p true 1 4 := fun t => c5633 h _x31 h24 t h22 h5 h8 h7 h23 h0 h15 h13
  have h26 : ¬ p false 3 6 := fun t => c772 h h4 h0 h24 h8 h1 t
  have h27 : ¬ p false 1 6 := fun t => c806 h t h4 h5 h8 h24 h7
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h25)
  have h29 : p true 3 6 := Classical.byContradiction (fun t => c18 h h26 t)
  have h30 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  have h31 : ¬ p true 3 4 := fun t => c18588 h h24 h15 h9 h28 h12 t h1 _x2 _x31
  have h32 : ¬ p true 4 5 := fun t => c581 h h9 h23 h29 h30 _x31 t
  have h33 : ¬ p true 2 5 := fun t => c711 h h17 h9 h10 t h13 h29
  have h34 : ¬ p true 4 6 := fun t => c529 h h9 h11 _x31 h13 h29 t
  exact c1487 h h20 h14 h33 h21 h25 h31 h32 h34
theorem c18619 (_x13 : ¬ p false 2 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c18565 h t _x13 _x2 _x31)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c18607 h t _x13 _x2 _x31)
  have h5 : ¬ p false 0 1 := fun t => c18614 h t _x13 _x2 _x31
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h5)
  have h8 : ¬ p true 1 3 := fun t => c18617 h t _x13 _x2 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 h9 h4 h1
  have h11 : ¬ p false 0 6 := fun t => c190 h t _x2 h0 h9 h4 h3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c17197 h _x2 h3 t h11 h9 h5)
  have h15 : ¬ p false 5 6 := fun t => c788 h h9 h0 h14 t h1 h4
  have h16 : ¬ p false 3 5 := fun t => c784 h h9 h0 h14 h3 h1 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h19 : ¬ p true 2 6 := fun t => c415 h h7 h6 _x31 h17 t h2
  have h20 : ¬ p true 1 2 := fun t => c475 h h13 h7 h2 t _x31 h17
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c18618 h t _x13 _x2 _x31)
  have h22 : ¬ p false 1 6 := fun t => c200 h h21 _x2 h0 t h3 h4
  have h23 : ¬ p false 1 4 := fun t => c224 h h21 _x2 h14 h3 t h9
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : ¬ p true 2 5 := fun t => c479 h h13 h7 h2 t _x31 h24
  have h27 : ¬ p true 3 4 := fun t => c599 h h13 h7 t h18 _x31 h24
  have h28 : ¬ p true 3 6 := fun t => c593 h h12 h7 h25 h24 t h18
  have h29 : ¬ p true 0 3 := fun t => c577 h h7 t h18 h17 h24 h25
  have h30 : ¬ p true 0 2 := fun t => c445 h h12 t h2 h25 h24 h17
  exact c1450 h h30 h20 h26 h19 h29 h8 h27 h28
theorem c18620 (_x34 : p true 2 4) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 _x20 h2 t
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t h2 _x16
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 0 1 := fun t => c152 h _x3 t h0 _x15 _x20 _x16
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 h0 t _x20 _x16
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c547 h h1 h8 h10 h6 h4 t
  have h12 : ¬ p true 2 5 := fun t => c427 h h1 h8 h10 h6 t _x34
  have h13 : ¬ p true 2 3 := fun t => c63 h h1 h8 _x31 h4 t _x34
  have h14 : ¬ p true 2 6 := fun t => c415 h h1 h8 _x31 h6 t _x34
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h16 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 h15 h2 _x20 t
  have h17 : ¬ p false 0 5 := fun t => c688 h t _x3 _x16 _x20 _x15 h15
  have h18 : ¬ p false 0 6 := fun t => c686 h t _x3 _x16 h2 h15 _x15
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h22 : ¬ p true 1 3 := fun t => c6727 h h3 h18 t
  have h23 : ¬ p true 1 4 := fun t => c591 h h21 h1 t _x31 h4 h19
  have h24 : ¬ p true 4 5 := fun t => c541 h h1 h8 h10 h19 h4 t
  have h25 : ¬ p true 4 6 := fun t => c529 h h1 h8 _x31 h4 h19 t
  have h26 : ¬ p true 1 2 := fun t => c13494 h h1 h20 _x3 h2 _x2 _x31 h10 _x15 h21 h11 h22 t
  exact c1487 h h26 h13 h12 h14 h23 h11 h24 h25
theorem c18621 (_x14 : p false 2 5) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h1 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 _x20 h0 t
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h4 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 _x14 h0 _x20 t
  have h5 : ¬ p false 0 6 := fun t => c686 h t _x3 _x16 h0 _x14 _x15
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h8 : ¬ p true 1 3 := fun t => c6727 h h1 h5 t
  have h9 : ¬ p true 1 4 := fun t => c591 h h7 h3 t _x31 h2 h6
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  exact c224 h _x3 _x2 _x15 _x20 h11 h10
theorem c18622 (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c18621 h t _x16 _x20 _x15 _x3 _x2 _x31
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : ¬ p true 2 4 := fun t => c18620 h t _x16 _x20 _x15 _x3 _x2 _x31
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 _x20 h5 t
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t h5 _x16
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 0 1 := fun t => c152 h _x3 t h0 _x15 _x20 _x16
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p false 1 6 := fun t => c200 h _x3 _x2 h0 t _x20 _x16
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c547 h h4 h11 h13 h9 h7 t
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 h15 _x16 h5
  have h17 : ¬ p false 1 4 := fun t => c224 h _x3 _x2 _x15 _x20 t h15
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h16 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : ¬ p true 1 2 := fun t => c13494 h h4 h18 _x3 h5 _x2 _x31 h13 _x15 _x27 h14 _x29 t
  have h21 : ¬ p true 3 6 := fun t => c593 h h18 h4 h19 h13 t h7
  have h22 : ¬ p true 0 3 := fun t => c577 h h4 t h7 h9 h13 h19
  have h23 : ¬ p true 0 2 := fun t => c457 h h4 t h2 h9 h13 h19
  exact c1455 h h23 h20 h3 _x36 h22 _x29 h14 h21
theorem c18623 (_x27 : p true 0 6) (_x36 : ¬ p true 2 6) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t h1 _x16
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 _x20 h1 t
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c18622 h t _x27 _x36 _x16 _x20 _x15 _x3 _x2 _x31)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h4 t h7)
  have h10 : ¬ p true 1 4 := fun t => c587 h _x27 h6 t h7 h5 h3
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h12 : ¬ p false 1 4 := fun t => c498 h h9 h11 h1 t h0 _x15
  exact c9 h h12 h10
theorem c18624 (_x27 : ¬ p true 0 6) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 1 3 := fun t => c11418 h _x17 _x27 t
  have h3 : ¬ p false 1 3 := fun t => c190 h h1 _x2 h0 t _x16 _x20
  exact c8 h h3 h2
theorem c18625 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 _x20 h1 t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h5 : ¬ p false 0 1 := fun t => c152 h _x3 t h0 _x15 _x20 _x16
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p false 2 5 := fun t => c18621 h t _x16 _x20 _x15 _x3 _x2 _x31
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c18624 h t _x16 h2 _x20 _x2)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c18623 h h9 t _x16 _x20 _x15 _x3 _x2 _x31)
  have h11 : ¬ p true 1 4 := fun t => c471 h h9 h4 t _x31 h8 h10
  have h12 : ¬ p true 1 3 := fun t => c279 h h9 h6 t h3 h8 h10
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  exact c224 h _x3 _x2 _x15 _x20 h13 h14
theorem c18626 (_x11 : p false 1 6) (_x20 : p false 4 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 _x11 _x20 _x19
  have h2 : ¬ p false 1 3 := fun t => c216 h _x3 _x2 _x13 _x20 _x11 t
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  exact c10284 h h3 h4
theorem c18627 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 _x20 h3 t
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c18625 h t _x20 _x15 _x3 _x2 _x31
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p false 1 6 := fun t => c18626 h t _x20 _x3 h2 _x2 h3
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c599 h t h1 h7 h5 _x31 h9
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p true 1 3 := fun t => c11418 h h4 h10 t
  have h13 : ¬ p false 1 3 := fun t => c226 h h11 _x3 t h0 h2 _x20
  exact c8 h h13 h12
theorem c18628 (_x17 : ¬ p false 3 5) (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x32 : p true 1 6) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x13 : p false 2 4) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c1774 h _x4 t _x16 _x20 _x5 _x10 _x17 _x21)
  have h5 : ¬ p true 0 1 := fun t => c543 h h1 t _x32 h2 h0 h3
  have h6 : ¬ p false 0 1 := fun t => c168 h _x3 t h4 _x13 _x15 _x18
  exact c1 h h6 h5
theorem c18629 (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c415 h _x25 _x22 _x31 _x42 _x36 t
  have h1 : ¬ p true 2 5 := fun t => c471 h _x27 _x25 _x30 _x31 t _x36
  have h2 : ¬ p true 1 2 := fun t => c469 h _x26 _x25 _x30 t _x36 _x42
  have h3 : ¬ p true 0 2 := fun t => c465 h _x25 t _x36 _x42 _x31 _x30
  exact c1459 h h3 h2 h0 h1 _x24 _x29 _x38 _x39
theorem c18630 (_x16 : ¬ p false 3 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 5 := fun t => c106 h t _x3 h3 h0 h1 h2
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h3
  have h7 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h1 h2 t h3
  have h8 : ¬ p false 4 6 := fun t => c18627 h t _x15 _x3 _x2 _x31
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h12 : ¬ p true 3 6 := fun t => c601 h h5 h10 h11 t _x32 _x31
  have h13 : ¬ p true 0 3 := fun t => c569 h h5 t h11 h9 _x32 _x31
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : ¬ p false 5 6 := fun t => c640 h _x3 _x2 h1 h2 t h14
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c18628 h t h15 h14 _x16 _x32 h6 h7 h4 h8 _x15 _x3 h1)
  have h18 : ¬ p false 0 1 := fun t => c28 h _x3 t h0 h1 h2 h17
  have h19 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t h2 h17
  have h20 : ¬ p false 0 6 := fun t => c638 h t _x2 h1 h2 h17 h14
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c6 h h20 t)
  have h24 : ¬ p true 3 5 := fun t => c547 h h10 h21 _x32 h16 t h11
  have h25 : ¬ p true 2 6 := fun t => c18629 h t h24 h23 h22 h21 h16 h13 h12 h5 _x29 h10 _x31
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c17835 h h13 _x32 h12 h10 h22 h23 h16 h24 t _x29 h25 _x31)
  have h27 : ¬ p true 2 5 := fun t => c453 h h10 h26 t _x31 _x32 h9
  have h28 : ¬ p true 2 4 := fun t => c449 h h5 h26 t h9 _x32 _x31
  have h29 : ¬ p true 1 2 := fun t => c437 h h10 h26 t _x31 h16 h9
  exact c1439 h h29 h28 h27 h25 h13 _x29 h24 h12
theorem c18631 (_x37 : p true 3 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x1 : ¬ p false 0 1) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x16 : p false 3 4) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p true 3 6 := fun t => c601 h _x26 _x25 _x37 t _x32 _x31
  have h3 : ¬ p true 0 3 := fun t => c569 h _x26 t _x37 _x41 _x32 _x31
  have h4 : ¬ p true 2 4 := fun t => c18528 h _x16 _x1 h0 h3 h1 _x27 _x32 _x41 t _x2 _x31
  have h5 : ¬ p true 2 6 := fun t => c18629 h t _x38 _x27 _x30 h0 _x42 h3 h2 _x26 _x29 _x25 _x31
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c17835 h h3 _x32 h2 _x25 _x30 _x27 _x42 _x38 t _x29 h5 _x31)
  have h7 : ¬ p true 2 5 := fun t => c453 h _x25 h6 t _x31 _x32 _x41
  have h8 : ¬ p true 1 2 := fun t => c437 h _x25 h6 t _x31 _x42 _x41
  exact c1439 h h8 h4 h7 h5 h3 _x29 _x38 h2
theorem c18632 (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x37 : ¬ p true 3 4) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c17898 h _x38 _x42 _x39 _x32 _x28 _x37 _x25 _x22 t _x29 _x36)
  have h1 : ¬ p true 2 5 := fun t => c453 h _x25 h0 t _x31 _x32 _x41
  have h2 : ¬ p true 2 4 := fun t => c449 h _x26 h0 t _x41 _x32 _x31
  exact c1437 h _x28 h2 h1 _x36 _x29 _x37 _x38 _x39
theorem c18633 (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c18632 h t _x39 _x28 _x37 _x22 _x38 _x42 _x32 _x26 _x29 _x41 _x25 _x31)
  have h1 : ¬ p true 2 4 := fun t => c415 h _x25 _x22 _x31 _x42 h0 t
  have h2 : ¬ p true 2 5 := fun t => c471 h _x27 _x25 _x30 _x31 t h0
  have h3 : ¬ p true 0 2 := fun t => c465 h _x25 t h0 _x42 _x31 _x30
  exact c1457 h h3 _x28 h1 h2 _x29 _x37 _x38 _x39
theorem c18634 (_x36 : p true 2 6) (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x25 : p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c465 h _x25 t _x36 _x42 _x31 _x30
  exact c18239 h _x27 _x24 _x38 _x39 h0 _x30 _x28 _x25 _x26 _x29 _x36 _x31
theorem c18635 (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c18630 h t _x32 _x29 _x15 _x3 _x2 _x31)
  have h3 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t h1 h2
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 5 := fun t => c106 h t _x3 h6 h0 h5 h1
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 4 6 := fun t => c18627 h t _x15 _x3 _x2 _x31
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h13 : ¬ p false 0 1 := fun t => c28 h _x3 t h0 h5 h1 h12
  have h14 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t h1 h12
  have h15 : ¬ p false 0 6 := fun t => c694 h t _x3 h12 h1 h5 _x15
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h19 : ¬ p true 3 4 := fun t => c18631 h t h18 h17 h13 _x38 h4 h2 _x32 h8 _x29 h10 h11 _x2 _x31
  have h20 : ¬ p true 1 2 := fun t => c13494 h h11 h8 _x3 h1 _x2 _x31 _x32 _x15 h18 h19 _x29 t
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18633 h t h20 h19 h18 h17 h16 _x38 h4 _x32 h8 _x29 h10 h11 _x31)
  have h22 : ¬ p true 0 3 := fun t => c583 h h8 t h21 h10 h17 _x31
  have h23 : ¬ p true 2 4 := fun t => c18528 h h2 h13 h16 h22 h6 h18 _x32 h10 t _x2 _x31
  have h24 : ¬ p true 2 6 := fun t => c18634 h t h22 h21 h20 h18 h17 _x38 h4 h8 _x29 h11 _x31
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c17950 h h19 h4 _x38 h23 h13 h17 h11 h18 h20 t _x29 h24 _x31)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c17556 h h21 h17 t _x32 h20 h11 h16 h23 h10 h8 _x29 h24 _x31)
  exact c453 h h11 h25 h26 _x31 _x32 h10
theorem c18636 (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 _x32 _x41
  have h1 : ¬ p true 2 5 := fun t => c453 h _x25 _x23 t _x31 _x32 _x41
  exact c17761 h _x22 _x41 _x37 _x42 _x25 h0 h1 _x38 _x23 _x29 _x36 _x31
theorem c18637 (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c529 h _x25 _x22 _x31 _x38 t _x41
  have h1 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 _x32 _x41
  have h2 : ¬ p true 0 2 := fun t => c18636 h t _x36 _x22 _x37 _x38 _x42 _x32 _x29 _x41 _x25 _x31
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c1450 h h2 _x28 t _x36 h1 _x29 _x37 h0)
  exact c18047 h _x22 _x42 _x38 _x41 _x25 _x32 h3 h2 _x29 _x36 _x31
theorem c18638 (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c529 h _x25 _x22 _x31 _x38 t _x41
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 _x32 _x41
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c18637 h t _x28 _x22 _x37 _x38 _x42 _x32 _x29 _x41 _x25 _x31)
  have h6 : ¬ p true 2 4 := fun t => c415 h _x25 _x22 _x31 _x42 h5 t
  have h7 : ¬ p true 2 5 := fun t => c409 h _x25 _x22 _x31 t h5 _x41
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c1460 h t _x28 h6 h7 h2 _x29 _x37 h0)
  have h10 : ¬ p false 1 4 := fun t => c820 h t h3 h1 _x15 h8 h4
  have h11 : ¬ p true 1 4 := fun t => c463 h _x26 h9 h5 _x41 t _x31
  exact c9 h h10 h11
theorem c18639 (_x22 : p true 0 1) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 _x32 _x41
  have h1 : ¬ p true 3 6 := fun t => c529 h _x25 _x22 _x31 _x38 t _x41
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c18638 h t _x22 _x37 _x38 _x42 _x32 _x26 _x29 _x41 _x15 _x25 _x31)
  have h3 : ¬ p true 0 2 := fun t => c437 h _x25 t h2 _x31 _x42 _x41
  have h4 : ¬ p true 2 4 := fun t => c477 h _x26 _x25 t h2 _x32 _x42
  have h5 : ¬ p true 2 5 := fun t => c487 h _x26 _x25 _x41 _x32 h2 t
  have h6 : ¬ p true 2 6 := fun t => c489 h _x26 _x25 _x41 t h2 _x31
  exact c1445 h h3 h4 h5 h6 h0 _x29 _x37 h1
theorem c18640 (_x37 : ¬ p true 3 4) (_x11 : ¬ p false 1 6) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x16 : p false 3 4) (_x32 : p true 1 6) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 _x32 h1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 0 5 := fun t => c106 h t _x3 h4 h0 _x13 h3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c18639 h t _x37 _x38 _x42 _x32 h6 _x29 h1 _x15 _x25 _x31
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c28 h _x3 h8 h0 _x13 h3 t
  have h10 : ¬ p false 2 5 := fun t => c32 h _x3 h8 h0 t h3 _x16
  have h11 : ¬ p false 0 6 := fun t => c158 h t h8 h4 _x16 _x13 _x15
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c1884 h h5 _x10 h10 h9 h11 _x11 t _x20)
  have h15 : ¬ p true 2 4 := fun t => c479 h h13 _x25 t h12 _x31 _x32
  have h16 : ¬ p true 0 2 := fun t => c453 h _x25 t h12 _x31 _x32 h1
  have h17 : ¬ p true 1 2 := fun t => c487 h h6 _x25 h1 _x32 t h12
  have h18 : ¬ p false 1 4 := fun t => c168 h _x3 h8 t _x13 _x15 h14
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c593 h h6 _x25 h19 _x32 t _x38
  have h21 : ¬ p true 2 6 := fun t => c471 h h13 _x25 h19 _x31 h12 t
  exact c1455 h h16 h17 h15 h21 h2 _x29 _x37 h20
theorem c18641 (_x37 : p true 3 4) (_x38 : p true 3 5) (_x16 : p false 3 4) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 6 := fun t => c601 h _x26 _x25 _x37 t _x32 _x31
  have h2 : ¬ p true 0 1 := fun t => c543 h _x26 t _x32 _x41 _x37 _x38
  have h3 : ¬ p true 0 6 := fun t => c599 h t _x25 _x37 _x38 _x31 _x32
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  exact c146 h h6 h5 h0 _x13 _x16 h4
theorem c18642 (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 0 5 := fun t => c106 h t _x3 h3 h0 h1 h2
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h1 h2 t h3
  have h7 : ¬ p false 4 6 := fun t => c18627 h t _x15 _x3 _x2 _x31
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c18630 h t _x32 _x29 _x15 _x3 _x2 _x31)
  have h11 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t h2 h10
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c18635 h t _x32 _x29 _x15 _x3 _x2 _x31)
  have h14 : ¬ p true 3 4 := fun t => c18641 h t h13 h10 _x32 h5 h8 h9 h1 _x31
  have h15 : ¬ p true 0 1 := fun t => c18639 h t h14 h13 h12 _x32 h5 _x29 h8 _x15 h9 _x31
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c18640 h h14 t h13 h12 h10 _x32 h6 _x29 h7 _x15 h9 _x3 h1 _x31)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  exact c180 h _x3 h17 h16 _x15 h1 h10
theorem c18643 (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 1 6 := fun t => c18642 h t _x29 _x15 _x3 _x2 _x31
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c814 h h5 h1 t h3 h2 _x15
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 0 5 := fun t => c106 h t _x3 h1 h0 h2 h3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c18627 h t _x15 _x3 _x2 _x31
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t h3 h13
  have h15 : ¬ p false 0 6 := fun t => c214 h t _x2 h2 h13 h1 h5
  have h16 : ¬ p false 1 4 := fun t => c18481 h t h1 h13 _x3 h12 h5 h10 _x2 _x31
  have h17 : ¬ p false 0 1 := fun t => c180 h _x3 t h5 _x15 h2 h13
  have h18 : ¬ p false 2 5 := fun t => c806 h h5 h1 h13 h3 t _x15
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h24 : ¬ p true 0 3 := fun t => c17807 h t h20 _x3 h12 h13 h11 h7 _x2 _x15 _x31
  have h25 : ¬ p true 3 6 := fun t => c523 h h9 h22 h21 h11 t h7
  have h26 : ¬ p true 2 6 := fun t => c471 h h20 h12 h21 _x31 h23 t
  have h27 : ¬ p true 0 2 := fun t => c405 h t h22 h21 h11 h19 h23
  exact c17850 h h9 h19 h20 h25 h7 h11 _x37 h21 h24 h17 h27 _x29 h26
theorem c18644 (_x22 : p true 0 1) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c18643 h t _x29 _x15 _x3 _x2 _x31)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p true 1 6 := fun t => c18642 h t _x29 _x15 _x3 _x2 _x31
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c814 h h6 h2 t h4 h3 _x15
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h2
  have h10 : ¬ p false 0 5 := fun t => c106 h t _x3 h2 h0 h3 h4
  have h11 : ¬ p false 4 6 := fun t => c18627 h t _x15 _x3 _x2 _x31
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h14 : ¬ p true 0 6 := fun t => c527 h t _x22 _x31 h8 h1 h12
  have h15 : ¬ p true 3 6 := fun t => c529 h h13 _x22 _x31 h8 t h12
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p false 3 4 := fun t => c244 h h16 _x3 t h3 h0 h6
  have h19 : ¬ p false 1 4 := fun t => c230 h h16 _x3 h2 t h3 _x15
  have h20 : ¬ p false 5 6 := fun t => c640 h _x3 _x2 h3 h4 t h17
  exact c8092 h h10 h20 h11 h18 h9 _x3 h6 h7 _x2 h19 h17
theorem c18645 (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c18627 h t _x15 _x3 _x2 _x31
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 5 := fun t => c106 h t _x3 h6 h0 h4 h5
  have h8 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h4 h5 t h6
  have h9 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h6
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h11 : ¬ p true 1 6 := fun t => c18642 h t _x29 _x15 _x3 _x2 _x31
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 3 5 := fun t => c814 h h12 h6 t h5 h4 _x15
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c18643 h t _x29 _x15 _x3 _x2 _x31)
  have h16 : ¬ p true 0 1 := fun t => c18644 h t _x29 _x15 _x3 _x2 _x31
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c180 h _x3 h17 h12 _x15 h4 t
  have h19 : ¬ p false 5 6 := fun t => c428 h _x2 h17 h12 t h5 h4
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c1774 h h9 t h18 h1 h7 h8 h13 h19)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : ¬ p false 3 6 := fun t => c212 h _x3 _x2 h4 h20 h12 t
  have h23 : ¬ p false 2 5 := fun t => c104 h _x3 _x2 t h5 h20 h6
  have h24 : ¬ p false 0 6 := fun t => c230 h t _x3 h6 h20 h4 _x15
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h26 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h27 : p true 0 6 := Classical.byContradiction (fun t => c6 h h24 t)
  have h28 : ¬ p true 1 4 := fun t => c591 h h27 h3 t _x31 h14 h25
  have h29 : ¬ p true 2 4 := fun t => c711 h h27 h3 t h26 h14 h25
  have h30 : ¬ p true 0 2 := fun t => c655 h h3 t h26 h21 h25 h15
  have h31 : ¬ p true 2 3 := fun t => c729 h h10 h3 h2 h25 t h26
  have h32 : ¬ p true 2 6 := fun t => c719 h h27 h3 h15 h14 h26 t
  exact c1205 h h16 _x29 h28 h11 h30 h31 h29 h32
theorem c18646 (_x9 : p false 1 4) (_x29 : p true 1 3) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 6 := fun t => c498 h t h2 _x19 _x9 h0 _x15
  have h4 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 h0 _x9 _x19 t
  exact c6727 h h4 h3 _x29
theorem c18648 (_x34 : ¬ p true 2 4) (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x26 : ¬ p true 0 5) (_x41 : p true 4 6) (_x25 : p true 0 4) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c1548 h _x23 t _x34 _x36 _x26 _x38 _x40 _x42)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1543 h _x23 t _x34 _x36 _x26 _x38 _x40 _x42)
  exact c145 h _x25 _x22 h0 h1 _x39 _x41
theorem c18649 (_x23 : ¬ p true 0 2) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c18648 h t _x23 _x36 _x42 _x22 _x38 _x40 _x39 h0 _x41 _x25)
  have h2 : ¬ p true 2 3 := fun t => c167 h _x27 _x22 _x30 h1 t _x39
  have h3 : ¬ p true 1 2 := fun t => c255 h _x27 _x25 h1 t _x29 _x39
  exact c1553 h _x23 h3 h2 _x36 h0 _x38 _x40 _x42
theorem c18650 (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x37 : p true 3 4) (_x22 : p true 0 1) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c18649 h t _x36 _x42 _x22 _x38 _x30 _x40 _x39 _x27 _x29 _x41 _x25)
  have h2 : ¬ p true 2 3 := fun t => c209 h _x25 h1 t _x39 _x32 _x30
  have h3 : ¬ p true 1 2 := fun t => c193 h _x25 h1 t _x29 _x39 _x41
  have h4 : ¬ p true 2 4 := fun t => c215 h _x27 h1 t _x37 _x29 _x32
  exact c1538 h h3 h2 h4 _x36 h0 _x38 _x40 _x42
theorem c18651 (_x37 : p true 3 4) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c18645 h t _x15 _x3 _x2 _x31)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c698 h h5 _x3 t _x15 h1 h2
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h1 t h3)
  have h10 : ¬ p false 1 4 := fun t => c18646 h t h3 _x15 _x3 _x2 h2
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c591 h h9 h8 h11 _x31 t h7
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c28 h _x3 t h0 h1 h2 h13
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c603 h h9 h8 t _x31 h3 h7
  have h17 : ¬ p false 4 6 := fun t => c18627 h t _x15 _x3 _x2 _x31
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c18292 h h3 h8 h1 t _x37 _x31
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 h0 t h20 h13
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c18650 h t h22 h19 _x37 h15 h12 h11 h16 h7 h9 h3 h18 h8)
  have h24 : ¬ p true 2 4 := fun t => c159 h h9 h15 h3 _x37 t h23
  have h25 : ¬ p true 1 2 := fun t => c151 h h8 h15 t h23 h7 _x37
  have h26 : ¬ p true 0 2 := fun t => c161 h t h15 h3 _x37 h18 h23
  have h27 : ¬ p true 2 3 := fun t => c157 h h8 h15 h3 t h23 h18
  exact c1558 h h26 h25 h27 h24 h4 h12 h16 h19
theorem c18652 (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p false 4 6 := fun t => c18627 h t _x15 _x3 _x2 _x31
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c18645 h t _x15 _x3 _x2 _x31)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h2 t h5)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : ¬ p false 1 3 := fun t => c106 h h8 _x3 t h0 h2 h3
  have h10 : ¬ p false 3 6 := fun t => c698 h h8 _x3 t _x15 h2 h3
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p false 1 4 := fun t => c18646 h t h5 _x15 _x3 _x2 h3
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c591 h h7 h1 h13 _x31 t h11
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c28 h _x3 t h0 h2 h3 h15
  have h17 : ¬ p false 0 6 := fun t => c694 h t _x3 h15 h3 h2 _x15
  have h18 : ¬ p true 3 4 := fun t => c18651 h t _x15 _x3 _x2 _x31
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h0 t h3 h19
  have h21 : ¬ p false 5 6 := fun t => c668 h _x3 _x2 _x15 t h3 h19
  exact c1368 h h16 h9 h12 h20 h17 h10 h4 h21
theorem c18653 (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1369 h _x1 _x8 _x9 _x10 t _x15 _x20 _x21)
  exact c10868 h _x16 _x3 _x15 _x25 h0 _x9 _x1 _x20 _x14 _x13 h1 _x29
theorem c18654 (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c18653 h t _x21 _x10 _x16 _x1 _x9 _x14 _x8 _x29 _x15 h2 _x3 _x13)
  have h4 : ¬ p false 3 6 := fun t => c642 h h1 _x2 _x13 h3 t _x17
  have h5 : ¬ p false 0 6 := fun t => c734 h t h1 _x17 _x12 _x13 h3
  exact c1370 h _x1 _x8 _x9 _x10 h5 _x15 h4 _x21
theorem c18655 (_x16 : p false 3 4) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x29 : p true 1 3) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c28 h _x3 t h0 _x13 _x19 _x17
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c114 h h3 _x3 _x12 h0 t _x19
  have h5 : ¬ p false 1 3 := fun t => c106 h h3 _x3 t h0 _x13 _x19
  have h6 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 h0 t _x19 _x16
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c18654 h t h6 _x16 h1 _x17 h4 _x12 _x14 h5 _x29 _x15 _x3 _x13 _x2)
  have h8 : ¬ p false 0 6 := fun t => c670 h t _x3 _x12 _x13 _x19 h7
  have h9 : ¬ p false 4 6 := fun t => c624 h h3 _x2 _x12 _x16 t h7
  have h10 : ¬ p false 3 6 := fun t => c640 h _x3 _x2 _x13 _x19 h7 t
  exact c1371 h h1 h5 h4 h6 h8 _x15 h10 h9
theorem c18656 (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h2 t _x29)
  have h4 : ¬ p false 2 6 := fun t => c18652 h t _x3 _x2 _x31
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c253 h h3 h1 _x30 _x29 t h5
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 2 5 := fun t => c471 h h3 h1 _x30 _x31 t h5
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h13 : ¬ p false 0 1 := fun t => c28 h _x3 t h0 h2 h11 h12
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p false 3 4 := fun t => c18655 h t h12 h7 h9 _x29 h4 _x3 h2 _x2 h11
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c18292 h _x29 h1 h2 t h16 _x31
  have h18 : ¬ p true 1 2 := fun t => c259 h h3 h1 h16 _x29 t h5
  have h19 : ¬ p true 2 4 := fun t => c159 h h3 h14 _x29 h16 t h5
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h21 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 h0 t h20 h12
  have h22 : ¬ p false 3 6 := fun t => c640 h _x3 _x2 h2 h11 h20 t
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : ¬ p true 0 2 := fun t => c219 h h1 t h5 h23 _x29 h16
  have h26 : ¬ p true 4 5 := fun t => c603 h h3 h1 t _x31 _x29 h24
  exact c1558 h h25 h18 h6 h19 h10 _x38 h26 h17
theorem c18657 (_x30 : p true 1 4) (_x29 : p true 1 3) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h0 t _x29)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c18656 h t _x30 _x29 _x3 _x2 _x31)
  have h5 : ¬ p true 3 6 := fun t => c591 h h1 h2 _x30 _x31 h4 t
  have h6 : ¬ p true 5 6 := fun t => c587 h h1 h2 _x30 _x29 h4 t
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  exact c640 h _x3 _x2 h0 h3 h8 h7
theorem c18658 (_x29 : p true 1 3) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 6 := fun t => c18652 h t _x3 _x2 _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h4 t _x29)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : ¬ p true 1 4 := fun t => c18657 h t _x29 _x3 _x2 _x31
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 h0 h10 h5 t
  have h12 : ¬ p false 2 3 := fun t => c114 h h8 _x3 t h0 h10 h5
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h11 t _x29)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : ¬ p false 1 6 := fun t => c500 h h14 h8 h5 h4 h0 t
  have h17 : ¬ p false 5 6 := fun t => c430 h h14 _x2 h0 h10 h5 t
  have h18 : ¬ p true 0 1 := fun t => c291 h h7 t _x31 h13 h15 h2
  have h19 : ¬ p true 4 5 := fun t => c725 h h7 h3 t h13 h15 h2
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h23 : ¬ p true 3 4 := fun t => c599 h h7 h3 t h13 _x31 h20
  have h24 : ¬ p true 2 4 := fun t => c257 h h7 h3 t h15 _x29 h20
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h26 : ¬ p true 2 5 := fun t => c13382 h h15 h20 h19 h21 h23 t h2 _x29 h24 _x31 h18
  have h27 : ¬ p false 2 5 := fun t => c32 h _x3 h22 h0 t h5 h25
  exact c14 h h27 h26
theorem c18660 (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 2 6 := fun t => c18652 h t _x3 _x2 _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p false 0 1 := fun t => c12544 h _x38 _x14 h1 h3 _x2 t _x20
  have h6 : ¬ p true 0 1 := fun t => c409 h h3 t _x31 h0 h2 h4
  exact c1 h h5 h6
theorem c18661 (_x9 : p false 1 4) (_x38 : p true 3 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h3 : ¬ p true 1 3 := fun t => c18658 h t _x3 _x2 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h2 h1 t h4
  have h6 : ¬ p false 0 5 := fun t => c106 h t _x3 h4 h0 h2 h1
  have h7 : ¬ p false 2 6 := fun t => c18652 h t _x3 _x2 _x31
  have h8 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 h0 _x9 h1 t
  have h9 : ¬ p false 2 5 := fun t => c104 h _x3 _x2 t h1 _x9 h4
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c18660 h t h9 _x38 _x3 _x2 _x31)
  have h11 : ¬ p false 1 6 := fun t => c18626 h t h10 _x3 h2 _x2 h1
  have h12 : ¬ p false 3 6 := fun t => c196 h _x3 _x2 h0 _x9 h10 t
  have h13 : ¬ p false 0 6 := fun t => c226 h t _x3 h4 h0 h2 h10
  exact c1886 h h6 h5 h9 h8 h13 h11 h7 h12
theorem c18662 (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c18661 h t _x38 _x3 _x2 _x31
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c18658 h t _x3 _x2 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 2 6 := fun t => c18652 h t _x3 _x2 _x31
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c18660 h t _x14 _x38 _x3 _x2 _x31)
  have h11 : ¬ p true 0 6 := fun t => c471 h t h7 h2 _x31 h9 h6
  have h12 : ¬ p false 0 6 := fun t => c226 h t _x3 h4 h0 h8 h10
  exact c6 h h12 h11
theorem c18663 (_x20 : p false 4 6) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h1 : ¬ p false 1 6 := fun t => c18626 h t _x20 _x3 _x13 _x2 _x19
  have h2 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 _x14 _x19 _x20 t
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  exact c593 h _x26 h0 _x30 h3 h4 _x38
theorem c18664 (_x32 : p true 1 6) (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x38 : p true 3 5) (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x25 : p true 0 4) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 0 2 := fun t => c465 h _x25 t _x36 h2 _x31 h3
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 0 5 := fun t => c106 h t _x3 h6 h0 _x13 h5
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c469 h h8 _x25 h3 t _x36 h2
  have h10 : ¬ p true 3 6 := fun t => c593 h h8 _x25 h3 _x32 t _x38
  have h11 : ¬ p true 0 3 := fun t => c577 h _x25 t _x38 h2 _x32 h3
  have h12 : ¬ p true 2 4 := fun t => c481 h h8 _x25 t _x36 _x32 _x31
  have h13 : ¬ p true 2 5 := fun t => c473 h h8 _x25 h3 _x32 _x36 t
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c1460 h h4 h9 h12 h13 h11 _x29 t h10)
  have h15 : ¬ p true 0 1 := fun t => c543 h h8 t _x32 h1 h14 _x38
  have h16 : ¬ p false 3 4 := fun t => c18641 h h14 _x38 t _x32 h8 h1 _x25 _x13 _x31
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c1774 h _x4 _x9 h16 _x20 h7 _x10 t _x21)
  exact c28 h _x3 h17 h0 _x13 h5 h18
theorem c18665 (_x18 : p false 3 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c758 h _x11 h0 _x13 _x19 t _x18
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c8092 h _x5 _x21 _x20 t _x4 _x3 _x11 h1 _x2 _x9 _x18)
  exact c770 h _x11 h0 _x14 _x19 h2 _x18
theorem c18666 (_x38 : p true 3 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h4 : ¬ p true 1 3 := fun t => c18658 h t _x3 _x2 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c106 h t _x3 h5 h0 h2 h3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 h5
  have h9 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h2 h3 t h5
  have h10 : ¬ p false 2 6 := fun t => c18652 h t _x3 _x2 _x31
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h13 : ¬ p false 1 4 := fun t => c18661 h t _x38 _x3 _x2 _x31
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c469 h h7 h12 h14 t h11 h1
  have h16 : ¬ p true 0 2 := fun t => c465 h h12 t h11 h1 _x31 h14
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c18662 h t _x38 _x3 _x2 _x31)
  have h18 : ¬ p false 4 6 := fun t => c18663 h t h17 h14 _x38 h7 _x3 h2 _x2 h3
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c18664 h t h18 h13 _x38 _x21 h8 h9 h4 h11 h12 _x3 h2 _x31
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c18665 h t h21 h18 h17 h13 _x21 h8 h6 _x3 h2 _x2 h3
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 0 6 := fun t => c591 h t h12 h14 _x31 _x38 h23
  have h25 : ¬ p true 0 3 := fun t => c583 h h7 t h23 h19 h14 _x31
  have h26 : ¬ p false 3 5 := fun t => c18240 h h25 h23 h16 h14 _x2 h15 h12 t h7 h4 h17 h11 _x31
  have h27 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h24)
  have h28 : p false 3 4 := Classical.byContradiction (fun t => c1774 h h8 h13 t h18 h6 h9 h26 _x21)
  exact c244 h h27 _x3 h28 h2 h0 h21
theorem c18668 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 6 := fun t => c18652 h t _x3 _x2 _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 3 5 := fun t => c18666 h t _x21 _x3 _x2 _x31
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t h5 h7
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c465 h h3 t h2 h4 _x31 h9
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h12 : ¬ p true 1 3 := fun t => c18658 h t _x3 _x2 _x31
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c106 h t _x3 h13 h0 h11 h5
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c469 h h15 h3 h9 t h2 h4
  have h17 : ¬ p true 0 3 := fun t => c583 h h15 t _x39 _x41 h9 _x31
  exact c18240 h h17 _x39 h10 h9 _x2 h16 h3 h7 h15 h12 _x14 h2 _x31
theorem c18669 (_x41 : p true 4 6) (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 6 := fun t => c18652 h t _x3 _x2 _x31
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 3 5 := fun t => c18666 h t _x21 _x3 _x2 _x31
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t h5 h7
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c465 h h3 t h2 h4 _x31 h9
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h12 : ¬ p true 1 3 := fun t => c18658 h t _x3 _x2 _x31
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 0 5 := fun t => c106 h t _x3 h13 h0 h11 h5
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c469 h h15 h3 h9 t h2 h4
  have h17 : ¬ p false 0 1 := fun t => c28 h _x3 t h0 h11 h5 h7
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c397 h h15 h18 h9 t h2 h4
  have h20 : ¬ p true 2 5 := fun t => c409 h h3 h18 _x31 t h2 _x41
  have h21 : ¬ p true 3 6 := fun t => c18668 h t _x41 _x14 _x21 _x3 _x2 _x31
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c1457 h h10 h16 h19 h20 h12 t h6 h21)
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c1459 h h10 h16 h19 h20 t h12 h6 h21)
  exact c537 h h23 h18 _x31 h4 _x41 h22
theorem c18670 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x13 : p false 2 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c226 h t _x3 _x8 h0 _x13 _x20
  exact c17241 h _x20 _x15 h1 _x8 _x1
theorem c18671 (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c18658 h t _x3 _x2 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 2 6 := fun t => c18652 h t _x3 _x2 _x31
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h8 : ¬ p true 3 5 := fun t => c18666 h t _x21 _x3 _x2 _x31
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c28 h _x3 t h0 h6 h7 h9
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p false 4 6 := fun t => c18670 h t h10 h2 h3 _x3 h6
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c409 h h5 h11 _x31 t h4 h13
  have h15 : ¬ p false 2 5 := fun t => c18669 h h13 t _x21 _x3 _x2 _x31
  exact c14 h h15 h14
theorem c18672 (_x17 : p false 3 5) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p true 1 3 := fun t => c18658 h t _x3 _x2 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c106 h t _x3 h4 h0 h1 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c18652 h t _x3 _x2 _x31
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h10 : ¬ p true 1 2 := fun t => c489 h h6 h9 _x41 h8 t _x31
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c18671 h t _x3 _x2 _x31)
  have h12 : ¬ p false 3 6 := fun t => c760 h h4 h0 h1 h2 h11 t
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 0 1 := fun t => c28 h _x3 t h0 h1 h2 _x17
  have h15 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t h2 _x17
  have h16 : ¬ p false 0 6 := fun t => c310 h t _x2 h0 h4 _x17 h11
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h20 : ¬ p true 3 5 := fun t => c529 h h9 h17 _x31 t h13 _x41
  have h21 : ¬ p true 0 3 := fun t => c583 h h6 t h13 _x41 h18 _x31
  have h22 : ¬ p true 0 2 := fun t => c463 h h6 t h8 _x41 h18 _x31
  exact c18239 h h19 h21 h20 h13 h22 h18 h10 h9 h6 h3 h8 _x31
theorem c18673 (_x38 : p true 3 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c18658 h t _x3 _x2 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c18671 h t _x3 _x2 _x31)
  have h6 : ¬ p false 3 6 := fun t => c760 h h2 h0 h3 h4 h5 t
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c17407 h t _x3 _x2)
  have h9 : ¬ p false 1 4 := fun t => c18661 h t _x38 _x3 _x2 _x31
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c18662 h t _x38 _x3 _x2 _x31)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : ¬ p false 0 6 := fun t => c346 h t _x3 h2 h0 h10 h5
  have h13 : ¬ p true 0 6 := fun t => c591 h t h8 h11 _x31 _x38 h7
  exact c6 h h12 h13
theorem c18674 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : ¬ p true 1 3 := fun t => c18658 h t _x3 _x2 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c18671 h t _x3 _x2 _x31)
  have h5 : ¬ p true 3 5 := fun t => c18673 h t _x3 _x2 _x31
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c764 h h3 h0 h1 t h4 h6
  have h8 : ¬ p true 4 6 := fun t => c18672 h h6 t _x3 _x2 _x31
  exact c20 h h7 h8
theorem c18675 (_x36 : p true 2 6) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x24 : p true 0 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c169 h _x24 _x22 _x30 t _x36 _x39
  have h1 : ¬ p true 1 2 := fun t => c153 h _x24 _x22 t _x36 _x41 _x37
  have h2 : ¬ p true 2 3 := fun t => c175 h _x24 _x22 _x30 _x41 _x36 t
  have h3 : ¬ p true 0 2 := fun t => c173 h t _x22 _x30 _x37 _x39 _x36
  exact c1558 h h3 h1 h2 h0 _x26 _x38 _x40 _x42
theorem c18676 (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c18648 h t _x23 _x36 _x42 _x22 _x38 _x40 _x39 _x26 _x41 _x25)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c1553 h _x23 _x28 t _x36 _x26 _x38 _x40 _x42)
  exact c167 h _x27 _x22 _x30 h0 h1 _x39
theorem c18677 (_x28 : ¬ p true 1 2) (_x32 : p true 1 6) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x27 : p true 0 6) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x25 : p true 0 4) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c18676 h t _x28 _x36 _x42 _x26 _x30 _x38 _x40 _x27 _x41 _x39 _x22 _x25)
  have h1 : ¬ p true 2 3 := fun t => c209 h _x25 h0 t _x39 _x32 _x30
  have h2 : ¬ p true 2 4 := fun t => c185 h h0 _x22 _x32 _x39 _x37 t
  exact c1538 h _x28 h1 h2 _x36 _x26 _x38 _x40 _x42
theorem c18678 (_x30 : p true 1 4) (_x21 : p false 5 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : ¬ p false 4 6 := fun t => c764 h _x8 h0 h1 t _x21 _x17
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 _x17 h4
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p false 0 1 := fun t => c44 h _x2 t _x8 _x17 h4 h1
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c760 h _x8 h0 h1 h4 _x21 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c529 h h6 h8 _x31 t h10 h3
  have h12 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c533 h h13 h8 _x31 t h3 h10
  have h15 : ¬ p false 0 6 := fun t => c310 h t _x2 h0 _x8 _x17 _x21
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c583 h t h13 h10 h3 _x30 _x31
  have h18 : ¬ p true 5 6 := fun t => c585 h h6 h13 h10 t _x31 _x30
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h20 : ¬ p false 3 4 := fun t => c70 h h19 _x2 h0 _x8 t h4
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : ¬ p true 2 6 := fun t => c18675 h t h21 h18 h17 _x30 h11 h14 h3 h10 h8 h13
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h24 : ¬ p false 1 6 := fun t => c814 h t _x8 _x17 h4 h1 h23
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h26 : p true 1 2 := Classical.byContradiction (fun t => c18677 h t h25 h22 h21 h18 h17 _x30 h11 h14 h16 h3 h10 h8 h6)
  have h27 : ¬ p true 2 4 := fun t => c247 h h6 h13 h10 h25 h26 t
  exact c10846 h h18 h10 h13 h6 h21 h22 h25 h26 h8 h3 h27 h17
theorem c18679 (_x21 : p false 5 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p false 0 1 := fun t => c44 h _x2 t _x8 _x17 h2 h1
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 _x17 h2
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c760 h _x8 h0 h1 h2 _x21 t
  have h10 : ¬ p false 4 6 := fun t => c764 h _x8 h0 h1 t _x21 _x17
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h13 : ¬ p true 4 5 := fun t => c533 h h8 h4 _x31 t h12 h11
  have h14 : ¬ p true 3 5 := fun t => c529 h h6 h4 _x31 t h11 h12
  have h15 : ¬ p true 1 4 := fun t => c18678 h t _x21 _x8 _x17 _x2 _x31
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 0 5 := fun t => c90 h t _x2 h1 h16 _x8 _x17
  have h18 : ¬ p false 2 6 := fun t => c816 h h16 _x8 _x17 _x21 t h1
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1121 h h3 h7 h5 h17 t h18 h9 h10)
  have h22 : ¬ p true 1 2 := fun t => c489 h h19 h6 h12 h20 t _x31
  have h23 : ¬ p true 2 5 := fun t => c289 h h8 h4 _x31 t h20 h11
  have h24 : ¬ p false 3 4 := fun t => c754 h h21 h0 h1 t _x17 _x21
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h24 t)
  have h26 : ¬ p true 1 6 := fun t => c601 h h19 h6 h25 h11 t _x31
  have h27 : ¬ p true 5 6 := fun t => c535 h h6 h4 _x31 t h11 h25
  have h28 : p true 1 3 := Classical.byContradiction (fun t => c1337 h h22 t h15 h26 h23 h14 h13 h27)
  exact c10284 h h19 h28
theorem c18680 (_x11 : p false 1 6) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x19 : p false 4 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c810 h _x11 _x8 _x17 _x14 _x13 t
  have h1 : ¬ p false 2 6 := fun t => c814 h _x11 _x8 _x17 _x19 _x13 t
  exact c12300 h _x12 _x9 _x3 _x11 _x4 h1 _x16 _x14 _x19 _x5 _x1 h0
theorem c18681 (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 _x16 _x19
  have h2 : ¬ p false 0 1 := fun t => c44 h _x2 t _x8 _x17 _x19 _x13
  have h3 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 _x17 _x19
  have h4 : ¬ p false 4 6 := fun t => c17194 h _x16 _x11 _x3 _x19 _x14 _x2 t _x15 _x8 h2
  exact c17253 h h1 _x13 _x21 _x3 _x17 _x19 h4 _x15 h3 h2
theorem c18682 (_x36 : p true 2 6) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 _x17 h1
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p false 5 6 := fun t => c18679 h t _x8 _x17 _x2 _x31
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c585 h h3 h7 _x39 h5 _x31 t
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 _x16 h1
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h12 : ¬ p false 0 1 := fun t => c44 h _x2 t _x8 _x17 h1 h11
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c289 h h7 h13 _x31 t _x36 _x39
  have h15 : ¬ p true 2 3 := fun t => c295 h h7 h13 _x31 h5 _x36 t
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h18 : ¬ p false 1 6 := fun t => c18680 h t h17 h16 h9 h10 _x16 h12 h2 _x8 _x17 h6 h11 h1
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c18681 h t h18 h16 _x16 h4 _x8 _x17 h6 h11 _x2 h1)
  have h20 : ¬ p false 4 6 := fun t => c784 h _x8 h0 h19 t h1 _x17
  have h21 : ¬ p false 3 6 := fun t => c780 h h9 h0 h19 t _x17 h1
  exact c1118 h h12 h6 h2 h10 h18 h21 h20 h4
theorem c18683 (_x39 : p true 3 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 _x16 h1
  have h3 : ¬ p false 5 6 := fun t => c18679 h t _x8 _x17 _x2 _x31
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 _x17 h1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h8 : ¬ p false 0 1 := fun t => c44 h _x2 t _x8 _x17 h1 h7
  have h9 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c585 h h6 h10 _x39 h4 _x31 t
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p true 2 6 := fun t => c18682 h t _x39 _x16 _x8 _x17 _x2 _x31
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c784 h _x8 h0 h14 t h1 _x17
  have h16 : ¬ p false 1 6 := fun t => c814 h t _x8 _x17 h1 h7 h14
  have h17 : ¬ p false 3 6 := fun t => c780 h h12 h0 h14 t _x17 h1
  exact c1118 h h8 h9 h5 h2 h16 h17 h15 h3
theorem c18684 (_x15 : p false 2 6) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h3 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c18679 h t _x8 _x17 _x2 _x31
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 0 1 := fun t => c44 h _x2 t _x8 _x17 h1 h2
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p true 3 4 := fun t => c537 h h4 h8 _x31 h6 _x41 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c18683 h t h10 _x8 _x17 _x2 _x31
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c638 h t _x2 h2 h1 _x17 h12
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h15 : ¬ p false 1 6 := fun t => c758 h t h0 h2 h1 _x17 h12
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 h10 h1
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 _x17 h1
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 1 3 := fun t => c557 h h20 h4 t _x31 h6 _x41
  have h22 : ¬ p false 4 6 := fun t => c784 h _x8 h0 _x15 t h1 _x17
  have h23 : ¬ p false 1 4 := fun t => c780 h t h0 _x15 h12 _x17 h1
  have h24 : ¬ p true 2 4 := fun t => c18540 h h10 h7 h4 _x8 h14 h15 h22 t _x2 _x31
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  have h26 : p true 1 2 := Classical.byContradiction (fun t => c18633 h h11 t h9 h14 h25 h8 _x38 h6 h16 h18 h21 _x41 h20 _x31)
  have h27 : ¬ p true 2 6 := fun t => c14365 h h25 _x41 h20 h18 h4 t h14 h9 h21 h26
  have h28 : ¬ p true 0 2 := fun t => c437 h h20 t h26 _x31 h6 _x41
  have h29 : ¬ p true 2 5 := fun t => c487 h h18 h20 _x41 h16 h26 t
  exact c1442 h h28 h24 h29 h27 h21 h9 _x38 h11
theorem c18685 (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c18679 h t _x8 _x17 _x2 _x31
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 0 1 := fun t => c44 h _x2 t _x8 _x17 h4 h3
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 3 4 := fun t => c537 h h8 h6 _x31 h2 _x41 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p true 3 6 := fun t => c18683 h t h10 _x8 _x17 _x2 _x31
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c758 h t h0 h3 h4 _x17 h12
  have h14 : ¬ p false 0 6 := fun t => c638 h t _x2 h3 h4 _x17 h12
  have h15 : ¬ p false 2 6 := fun t => c18684 h t _x41 _x38 _x8 _x17 _x2 _x31
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c17286 h t h15 h14 _x8 h5)
  exact c18681 h h15 h13 h16 h10 h1 _x8 _x17 h7 h3 _x2 h4
theorem c18686 (_x20 : p false 4 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c18679 h t _x8 _x17 _x2 _x31
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 0 1 := fun t => c44 h _x2 t _x8 _x17 h4 h3
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 2 6 := fun t => c784 h _x8 h0 t _x20 h4 _x17
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c17197 h _x2 _x20 h9 t _x8 h5)
  have h12 : ¬ p true 2 3 := fun t => c295 h h8 h6 _x31 h2 h10 t
  have h13 : ¬ p false 2 3 := fun t => c626 h h11 _x2 t _x17 h4 _x20
  exact c12 h h13 h12
theorem c18687 (_x8 : p false 1 3) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 0 4 := fun t => c72 h t _x2 h0 _x8 _x17 h4
  have h6 : ¬ p false 0 1 := fun t => c44 h _x2 t _x8 _x17 h4 h3
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h9 : ¬ p false 4 6 := fun t => c18686 h t _x8 _x17 _x2 _x31
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c18685 h h10 t _x8 _x17 _x2 _x31)
  have h12 : ¬ p true 3 6 := fun t => c529 h h7 h8 _x31 h11 t h10
  have h13 : ¬ p true 1 6 := fun t => c573 h h7 h2 h11 _x31 t h10
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  exact c758 h h15 h0 h3 h4 _x17 h14
theorem c18688 (_x11 : p false 1 6) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : ¬ p false 1 3 := fun t => c18687 h t _x17 _x2 _x31
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c557 h h1 h5 h3 _x31 t _x41
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h9 : ¬ p true 4 5 := fun t => c18206 h h3 _x41 h5 h8 t _x31
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h8 t h3)
  have h14 : ¬ p false 3 6 := fun t => c318 h h12 _x2 h0 _x11 t _x17
  have h15 : ¬ p false 1 4 := fun t => c444 h h12 _x2 h8 t _x11 h7
  have h16 : ¬ p false 3 4 := fun t => c754 h _x11 h0 h8 t _x17 h7
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h20 : ¬ p true 3 5 := fun t => c529 h h1 h10 _x31 t h17 _x41
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c16701 h t h18 h6 h20 h19 h9 _x41 h5 h13 h17 h3 h10)
  have h22 : ¬ p true 2 6 := fun t => c18675 h t h19 h6 h11 h18 h20 h9 _x41 h17 h10 h5
  have h23 : ¬ p true 2 3 := fun t => c177 h h21 h10 h18 _x41 h17 t
  have h24 : ¬ p true 1 2 := fun t => c193 h h1 h21 t h3 h17 _x41
  have h25 : ¬ p true 2 4 := fun t => c165 h h21 h10 h3 h17 _x41 t
  exact c1538 h h24 h23 h25 h22 h11 h20 h9 h6
theorem c18689 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c18648 h _x34 t _x36 _x42 h1 _x38 _x40 _x39 h2 _x41 h0)
  have h4 : ¬ p true 1 2 := fun t => c193 h h0 h3 t _x29 _x39 _x41
  have h5 : ¬ p true 2 3 := fun t => c205 h h0 h3 t _x29 _x32 _x41
  exact c1538 h h4 h5 _x34 _x36 h2 _x38 _x40 _x42
theorem c18690 (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c11921 h _x32 _x42 h2 h1 _x39 _x41 _x24 t _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c18689 h t h5 _x39 _x38 _x32 _x40 _x42 _x41 _x1 _x29)
  have h7 : ¬ p true 2 3 := fun t => c157 h h1 h2 _x29 t h6 _x41
  have h8 : ¬ p true 1 2 := fun t => c229 h h1 _x24 _x29 t h6 _x41
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c1558 h t h8 h7 h5 h3 _x38 _x40 _x42)
  have h10 : ¬ p true 3 4 := fun t => c219 h h1 h9 h6 _x32 _x29 t
  have h11 : ¬ p true 1 4 := fun t => c223 h h1 h9 h6 _x39 _x29 t
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  exact c74 h h4 _x2 h0 h13 h12 _x17
theorem c18691 (_x36 : p true 2 6) (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x24 : p true 0 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 2 3 := fun t => c157 h h0 h1 _x29 t _x36 _x41
  have h3 : ¬ p true 0 2 := fun t => c161 h t h1 _x29 _x37 _x41 _x36
  exact c16699 h _x36 h2 h3 _x42 _x38 _x37 _x40 _x41 _x24 _x27 _x29 h1
theorem c18692 (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x11 : ¬ p false 1 6) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x8 : ¬ p false 1 3) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 4 5 := fun t => c18206 h h3 _x41 h1 h2 t _x31
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h2 t h3)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : ¬ p true 2 4 := fun t => c18545 h h1 _x8 h5 h7 _x11 _x41 t _x2 _x31
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c1538 h t _x33 h8 _x36 h6 _x38 h4 _x42)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c1543 h t _x33 h8 _x36 h6 _x38 h4 _x42)
  exact c191 h h5 h10 h9 h3 _x37 _x41
theorem c18693 (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 1 3 := fun t => c18687 h t _x17 _x2 _x31
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h7 t h4)
  have h9 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h12 : ¬ p true 5 6 := fun t => c557 h h1 h10 h4 _x31 t _x41
  have h13 : ¬ p true 4 5 := fun t => c18206 h h4 _x41 h10 h7 t _x31
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p false 1 6 := fun t => c18688 h t _x41 _x1 _x17 _x2 _x31
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c573 h h1 h10 t _x31 h16 _x41
  have h18 : ¬ p true 3 6 := fun t => c18690 h t h17 h16 h13 h12 _x41 _x1 h4 _x17 h10 _x2
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c636 h h6 _x2 h7 t h19 h14
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : ¬ p true 2 6 := fun t => c18691 h t h21 h17 h13 h12 _x41 _x1 h8 h4 h10
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h24 : ¬ p false 1 4 := fun t => c780 h t h0 h23 h19 _x17 h11
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c18692 h t h22 h21 h17 h15 h12 _x41 h3 _x2 _x31)
  have h27 : ¬ p true 2 4 := fun t => c155 h h8 h2 h4 h26 t _x41
  have h28 : ¬ p true 1 2 := fun t => c143 h h8 h2 t h26 h21 _x41
  have h29 : ¬ p true 0 2 := fun t => c207 h h8 t h26 h21 h25 h16
  exact c1548 h h29 h28 h27 h22 h5 h17 h13 h12
theorem c18694 (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c207 h _x27 t _x33 _x37 _x30 _x32
  have h1 : ¬ p true 1 2 := fun t => c251 h _x27 _x25 _x30 t _x33 _x39
  exact c1548 h h0 h1 _x34 _x36 _x26 _x38 _x40 _x42
theorem c18695 (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 3 := fun t => c18694 h t _x34 _x37 _x36 _x30 _x42 _x38 _x40 _x32 _x39 _x25 _x27 _x26
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c1538 h t h0 _x34 _x36 _x26 _x38 _x40 _x42)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c1543 h t h0 _x34 _x36 _x26 _x38 _x40 _x42)
  exact c195 h _x27 h2 h1 _x30 _x37 _x39
theorem c18696 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 3 := fun t => c18687 h t _x17 _x2 _x31
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c18693 h t _x1 _x17 _x2 _x31
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : ¬ p false 1 4 := fun t => c432 h h4 _x2 h0 t h6 h7
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h10 t h2)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h13 : ¬ p false 3 6 := fun t => c642 h h4 _x2 h10 h6 t _x17
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c603 h h11 h12 t _x31 h2 h14
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h17 : ¬ p false 1 6 := fun t => c438 h h4 _x2 h0 t h6 h16
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h20 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h23 : ¬ p false 3 4 := fun t => c662 h h4 _x2 h22 h6 t _x17
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h25 : ¬ p true 2 4 := fun t => c18599 h h18 h11 h19 h12 _x38 _x17 h21 h24 h6 t _x31
  exact c18695 h h25 h24 h3 _x36 h9 _x42 _x38 h15 h18 h14 h12 h11
theorem c18697 (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 3 := fun t => c18687 h t _x17 _x2 _x31
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h3 t h2)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c18693 h t _x1 _x17 _x2 _x31
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c642 h h7 _x2 h3 h9 t _x17
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c603 h h4 h5 t _x31 h2 h11
  have h13 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h16 : ¬ p false 1 4 := fun t => c432 h h7 _x2 h0 t h9 h15
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c18696 h t _x42 _x38 _x1 _x17 _x2 _x31)
  have h19 : ¬ p true 2 4 := fun t => c18613 h h13 h17 h18 h2 t
  have h20 : ¬ p true 1 2 := fun t => c249 h h5 h14 h11 h18 t h17
  have h21 : ¬ p true 2 3 := fun t => c253 h h4 h5 h17 h2 t h18
  have h22 : ¬ p true 0 2 := fun t => c223 h h5 t h18 h11 h2 h17
  exact c1558 h h22 h20 h21 h19 h6 _x38 h12 _x42
theorem c18698 (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : ¬ p false 1 3 := fun t => c18687 h t _x17 _x2 _x31
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c18693 h t _x1 _x17 _x2 _x31
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c642 h h5 _x2 h1 h7 t _x17
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h1 t h3)
  have h12 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c595 h h11 h10 t h3 _x31 _x42
  have h15 : ¬ p true 1 4 := fun t => c585 h h10 h13 h9 _x42 _x31 t
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  exact c74 h h5 _x2 h0 h17 h16 _x17
theorem c18699 (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 3 := fun t => c18687 h t _x17 _x2 _x31
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h5 t h2)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : ¬ p true 4 6 := fun t => c18693 h t _x1 _x17 _x2 _x31
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c642 h h4 _x2 h5 h9 t _x17
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c18698 h t _x1 _x17 _x2 _x31
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c18697 h h12 t _x1 _x17 _x2 _x31)
  have h15 : ¬ p false 1 4 := fun t => c432 h h4 _x2 h0 t h9 h13
  have h16 : ¬ p true 1 4 := fun t => c591 h h6 h7 t _x31 h14 h11
  exact c9 h h15 h16
theorem c18700 (_x25 : p true 0 4) (_x38 : p true 3 5) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 3 := fun t => c18687 h t _x17 _x2 _x31
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c18699 h t _x17 _x2 _x31)
  have h7 : ¬ p false 3 4 := fun t => c26 h h4 h6 h0 h5 t _x17
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h5 t h2)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : ¬ p true 5 6 := fun t => c18292 h h2 _x25 h5 t h8 _x31
  have h12 : ¬ p true 1 6 := fun t => c599 h h9 _x25 h8 _x38 _x31 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  exact c428 h _x2 h6 h14 h13 h10 h5
theorem c18701 (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x8 : ¬ p false 1 3) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c384 h h3 _x1 h0 _x13 t _x21
  have h5 : ¬ p false 1 6 := fun t => c428 h _x2 _x1 t _x21 _x19 _x13
  have h6 : ¬ p false 0 6 := fun t => c382 h t _x1 h0 _x13 _x19 _x21
  have h7 : ¬ p false 2 6 := fun t => c392 h _x4 _x1 h0 t _x21 _x19
  exact c1736 h _x3 _x8 _x12 _x16 h6 h5 h7 h4
theorem c18702 (_x11 : ¬ p false 1 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 3 := fun t => c18687 h t _x17 _x2 _x31
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c18699 h t _x17 _x2 _x31)
  have h7 : ¬ p false 3 4 := fun t => c26 h h4 h6 h0 h5 t _x17
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h5 t h2)
  have h10 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h13 : ¬ p false 2 3 := fun t => c24 h _x4 h6 h0 t _x17 h12
  have h14 : ¬ p false 5 6 := fun t => c18701 h t h13 _x4 h7 h6 h1 h10 h5 _x2 h12
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c563 h h9 h11 h8 t _x31 h15
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h20 : ¬ p true 2 5 := fun t => c359 h h9 h11 h18 t _x31 h19
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c4202 h h17 h13 h5 h0 h6 h21 _x2 _x11 t h4 _x4)
  have h23 : ¬ p false 2 6 := fun t => c398 h h22 h6 h17 h12 h21 t
  have h24 : ¬ p false 4 6 := fun t => c386 h h22 h6 h0 h21 h12 t
  exact c1732 h h10 h1 h13 h7 _x11 h23 h24 h14
theorem c18703 (_x4 : p false 0 4) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 3 := fun t => c18687 h t _x17 _x2 _x31
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c18699 h t _x17 _x2 _x31)
  have h7 : ¬ p false 3 4 := fun t => c26 h h4 h6 h0 h5 t _x17
  have h8 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h10 : ¬ p false 2 3 := fun t => c24 h _x4 h6 h0 t _x17 h9
  have h11 : ¬ p false 5 6 := fun t => c18701 h t h10 _x4 h7 h6 h1 h8 h5 _x2 h9
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c18702 h t _x4 _x17 _x2 _x31)
  have h13 : ¬ p false 4 6 := fun t => c438 h h4 _x2 h0 h12 t h9
  have h14 : ¬ p false 0 6 := fun t => c500 h t h4 h9 h5 h0 h12
  have h15 : ¬ p false 2 6 := fun t => c418 h h4 h6 h12 t h5 h9
  exact c1733 h h8 h1 h10 h7 h14 h15 h13 h11
theorem c18704 (_x15 : ¬ p false 2 6) (_x40 : ¬ p true 4 5) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x8 : ¬ p false 1 3) (_x17 : p false 3 5) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c1736 h _x3 _x8 t _x16 _x6 _x11 _x15 _x20)
  have h8 : ¬ p true 2 4 := fun t => c233 h _x25 h5 h3 h0 h6 t
  have h9 : ¬ p true 1 2 := fun t => c229 h _x25 h5 h3 t h6 h1
  have h10 : ¬ p true 0 2 := fun t => c219 h _x25 t h6 h0 h3 h2
  have h11 : ¬ p false 1 4 := fun t => c56 h _x2 _x1 t _x19 _x17 h7
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c1558 h h10 h9 t h8 h4 _x38 _x40 _x42)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  exact c253 h _x27 _x25 h13 h3 h12 h6
theorem c18705 (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x24 : p true 0 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c18695 h _x34 _x37 h0 t _x30 _x42 _x38 _x40 _x32 _x39 _x25 _x27)
  have h2 : ¬ p true 1 2 := fun t => c229 h _x25 _x24 _x29 t h1 _x41
  have h3 : ¬ p true 0 2 := fun t => c219 h _x25 t h1 _x32 _x29 _x37
  have h4 : ¬ p true 2 3 := fun t => c253 h _x27 _x25 _x30 _x29 t h1
  exact c1558 h h3 h2 h4 _x34 h0 _x38 _x40 _x42
theorem c18706 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h5 : ¬ p false 1 3 := fun t => c18687 h t _x17 _x2 _x31
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c11192 h h3 t h6)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c18699 h t _x17 _x2 _x31)
  have h11 : ¬ p false 3 4 := fun t => c26 h h9 h10 h0 h3 t _x17
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c18703 h t _x17 _x2 _x31
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c18292 h h6 h14 h3 t h12 _x31
  have h16 : ¬ p true 3 5 := fun t => c18700 h h14 t _x17 _x2 _x31
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 4 6 := fun t => c384 h h9 h10 h0 h3 t h17
  have h19 : ¬ p false 1 6 := fun t => c428 h _x2 h10 t h17 h4 h3
  have h20 : ¬ p false 0 6 := fun t => c382 h t h10 h0 h3 h4 h17
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h23 : ¬ p true 4 5 := fun t => c18206 h h6 h21 h2 h3 t _x31
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c18704 h t h23 h20 h19 h18 h16 h15 h14 h11 h10 h8 h5 _x17 h1 _x2 h4)
  have h25 : ¬ p false 1 4 := fun t => c400 h _x2 h10 t h4 h17 h24
  have h26 : ¬ p false 3 6 := fun t => c270 h h9 h10 h0 h24 t _x17
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c18 h h26 t)
  have h29 : p true 2 4 := Classical.byContradiction (fun t => c18705 h t h28 h27 h23 h22 h21 h16 h15 h14 h12 h8 h6 h2)
  have h30 : p false 2 3 := Classical.byContradiction (fun t => c18521 h h5 h20 h8 t h19 h18 h29 _x2 _x31)
  exact c18545 h h2 h5 h8 h30 h19 h21 h29 _x2 _x31
theorem c18707 (_x37 : p true 3 4) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c573 h _x25 h4 h2 _x31 _x32 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h9 : ¬ p true 0 6 := fun t => c599 h t _x25 _x37 h2 _x31 _x32
  have h10 : ¬ p false 2 5 := fun t => c18597 h _x1 _x25 t h2 _x37 h6 _x2 _x31
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h12 : ¬ p true 1 3 := fun t => c11418 h h1 h9 t
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h14 : ¬ p false 5 6 := fun t => c382 h h11 _x1 h0 h7 h8 t
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 h15 t h6 h7
  have h18 : ¬ p true 1 4 := fun t => c577 h _x25 h4 h2 h16 _x32 t
  have h19 : ¬ p true 0 1 := fun t => c547 h _x25 t _x32 h16 h2 _x37
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h21 : ¬ p true 4 5 := fun t => c581 h _x25 h4 h20 _x32 _x31 t
  have h22 : ¬ p true 0 5 := fun t => c601 h t _x25 _x37 h20 _x32 _x31
  have h23 : ¬ p true 2 4 := fun t => c853 h _x32 _x31 h13 t _x37 h20
  have h24 : ¬ p true 0 2 := fun t => c333 h h4 t h13 _x31 _x32 h20
  exact c1049 h h19 h24 h22 h9 h18 h23 h21 h5
theorem c18708 (_x8 : p false 1 3) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 4 6 := fun t => c573 h _x25 h3 h1 _x31 _x32 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c18707 h t _x32 _x25 _x1 _x2 _x31
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c18624 h t h7 h0 h5 _x2)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h11 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 _x8 h7 h10 t
  have h12 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 _x8 h7 h5 t
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : ¬ p false 2 3 := fun t => c18180 h h12 t _x8 h1 _x1 _x2 _x25 h9 h11
  have h15 : ¬ p true 2 3 := fun t => c359 h h8 h3 t h13 _x31 _x32
  exact c12 h h14 h15
theorem c18709 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h6 : ¬ p true 4 6 := fun t => c573 h _x25 h4 h2 _x31 _x32 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c18708 h t _x32 _x25 _x1 _x2 _x31
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h1 t h9)
  have h11 : ¬ p true 2 5 := fun t => c18606 h h9 _x1 t h3 h7 _x31
  have h12 : ¬ p false 2 5 := fun t => c386 h h10 _x1 h0 t h5 h7
  exact c14 h h12 h11
theorem c18710 (_x6 : p false 0 6) (_x8 : p false 1 3) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x19 : p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t _x20 _x13
  have h2 : ¬ p false 3 4 := fun t => c190 h _x6 _x2 h0 _x8 t _x20
  have h3 : ¬ p false 1 5 := fun t => c434 h _x6 _x2 h0 t _x19 _x20
  have h4 : ¬ p false 2 3 := fun t => c154 h _x6 _x1 _x8 t _x13 _x20
  exact c1670 h _x3 h4 h2 h1 _x5 h3 _x14 _x21
theorem c18711 (_x37 : p true 3 4) (_x27 : p true 0 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 6 := fun t => c719 h _x27 _x25 _x37 _x38 _x35 t
  have h1 : ¬ p true 0 2 := fun t => c655 h _x25 t _x35 _x42 _x39 _x37
  have h2 : ¬ p true 0 1 := fun t => c535 h _x25 t _x31 _x42 _x39 _x37
  exact c17825 h _x34 _x25 h2 _x30 _x42 _x32 _x27 _x37 h1 _x29 h0
theorem c18712 (_x20 : p false 4 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h3 : ¬ p true 1 6 := fun t => c18709 h t _x25 _x1 _x2 _x31
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 h4 t h2 h1
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p false 2 5 := fun t => c424 h _x2 _x1 h4 _x20 h2 t
  have h12 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 h4 _x20 h2
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 1 3 := fun t => c18606 h t _x1 h13 h9 _x20 _x31
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 h16 t _x20 h1
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c585 h _x25 h10 h18 h6 _x31 t
  have h20 : ¬ p true 2 4 := fun t => c705 h _x25 h10 h18 h6 h13 t
  have h21 : ¬ p false 0 6 := fun t => c18710 h t h16 h12 h11 _x20 h5 _x1 h9 h1 _x2 h2
  have h22 : p true 0 6 := Classical.byContradiction (fun t => c6 h h21 t)
  have h23 : ¬ p true 3 4 := fun t => c18711 h t h22 h20 h19 h18 h15 h13 h6 h3 _x25 h8 _x31
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h25 : ¬ p false 2 3 := fun t => c188 h _x2 _x1 h4 _x20 h24 t
  have h26 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h16 h24 _x20 t
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h28 : p true 2 6 := Classical.byContradiction (fun t => c15 h h26 t)
  have h29 : ¬ p true 1 2 := fun t => c371 h h22 h14 _x31 t h27 h18
  have h30 : ¬ p true 0 1 := fun t => c287 h h22 t _x31 h13 h27 h18
  have h31 : ¬ p true 4 5 := fun t => c723 h h22 _x25 t h13 h27 h18
  have h32 : p true 4 6 := Classical.byContradiction (fun t => c1302 h h30 h29 h15 h3 h20 h23 h31 t)
  exact c727 h h14 _x25 h32 h28 h27 h8
theorem c18713 (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x36 : ¬ p true 2 6) (_x29 : ¬ p true 1 3) (_x41 : p true 4 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c529 h _x25 t _x31 _x38 _x39 _x41
  exact c13795 h _x36 _x34 _x30 _x39 _x33 _x41 h0 _x25 _x38 _x32 _x29
theorem c18714 (_x27 : p true 0 6) (_x14 : ¬ p false 2 5) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c18619 h t _x2 _x31)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c18457 h t _x31)
  have h2 : ¬ p true 1 6 := fun t => c18709 h t _x25 _x1 _x2 _x31
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c428 h _x2 _x1 h3 t h1 h0
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c18712 h t _x25 _x1 _x2 _x31
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c18674 h t _x2 _x31
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 2 3 := fun t => c677 h _x25 h9 t h10 h5 h7
  have h12 : ¬ p false 3 5 := fun t => c18706 h t _x2 _x31
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 2 6 := fun t => c693 h _x25 h9 h13 h10 t h7
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c12544 h h13 _x14 t _x25 _x2 _x1 h6)
  have h16 : ¬ p true 1 3 := fun t => c557 h _x25 h9 t _x31 h5 h7
  have h17 : ¬ p true 1 4 := fun t => c571 h _x27 h9 h13 _x31 t h7
  have h18 : ¬ p true 2 4 := fun t => c691 h _x27 h9 h13 h10 t h7
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p true 3 6 := fun t => c18713 h t h18 h17 h11 h14 h16 h7 h2 _x25 h13 _x31
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : ¬ p false 3 4 := fun t => c172 h _x2 _x1 h19 t h21 h15
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h24 : ¬ p true 0 2 := fun t => c657 h h9 t h10 h5 h7 h23
  exact c17962 h h13 h23 h11 h7 h9 _x27 h2 h24 h16 h14 _x31
end A5.SevenCert
