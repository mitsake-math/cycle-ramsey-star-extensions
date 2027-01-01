import A5Seven018
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c4332 (_x40 : p true 4 5) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 2 4 := fun t => c4328 h t _x37 _x20 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h2 h0 h4
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h4 h0 h2
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h11 : ¬ p false 1 2 := fun t => c4331 h t _x40 h3 _x37 h8 _x5 _x4 _x3 _x2 _x1
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c789 h h6 h12 t h9 _x40 _x37
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t h14 h0 h2
  have h16 : ¬ p false 3 6 := fun t => c712 h _x5 _x4 h4 h14 t h2
  have h17 : ¬ p false 5 6 := fun t => c696 h _x4 _x3 h2 t h14 h4
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1363 h h11 h5 h7 t h10 h16 _x20 h17)
  have h20 : ¬ p true 2 3 := fun t => c743 h h18 h12 t _x37 _x40 h9
  have h21 : ¬ p false 2 3 := fun t => c62 h _x4 _x1 h19 h2 t h4
  exact c12 h h21 h20
theorem c4333 (_x11 : p false 1 6) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c4328 h t _x37 _x20 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h3 h1 h5
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p true 4 5 := fun t => c4332 h t _x37 _x20 _x5 _x4 _x3 _x2 _x1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 1 2 := fun t => c28 h _x3 _x1 t h5 h10 h3
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c777 h h7 h12 t h8 h0 _x37
  have h14 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h5 h1 h3
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : ¬ p false 2 6 := fun t => c300 h _x3 _x1 _x11 t h1 h3
  have h19 : ¬ p false 3 6 := fun t => c304 h _x2 _x1 _x11 t h3 h1
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c1366 h h11 h6 h14 t h16 h18 h19 _x20)
  have h23 : ¬ p true 0 3 := fun t => c243 h h17 t _x37 h15 h12 h20
  have h24 : ¬ p false 2 3 := fun t => c62 h _x4 _x1 h22 h3 t h5
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 1 5 := fun t => c745 h t h12 h25 _x37 h0 h8
  have h27 : ¬ p true 0 1 := fun t => c143 h h17 t h12 h25 _x37 h0
  exact c4316 h h21 h27 h26 h23 h25 h9 h12 h13 h15 _x37 h2 h17
theorem c4334 (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x32 : p true 1 6) (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 2 5 := fun t => c777 h h2 h3 t _x42 h1 _x37
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c1366 h _x7 _x8 _x9 t _x6 _x15 _x18 _x20)
  have h9 : ¬ p true 2 3 := fun t => c3916 h _x37 t h7 _x40 _x13 h0 h5 _x38 _x32 h1 _x42 h4 h3 _x4 _x1
  have h10 : ¬ p false 2 3 := fun t => c62 h _x4 _x1 h8 h6 t _x13
  exact c12 h h10 h9
theorem c4335 (_x18 : ¬ p false 3 6) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 1 2 := fun t => c28 h _x3 _x1 t _x13 h3 h2
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c777 h h1 h5 t _x42 h0 _x37
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c4334 h t _x18 _x32 h4 _x40 _x9 _x8 _x13 _x37 _x20 _x38 _x42 _x6 _x4 _x1)
  have h11 : ¬ p false 5 6 := fun t => c696 h _x4 _x3 h2 t h10 _x13
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c1363 h h4 _x8 _x9 t _x6 _x18 _x20 h11)
  have h13 : ¬ p false 2 3 := fun t => c62 h _x4 _x1 h12 h2 t _x13
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c235 h h8 t h14 h5 h7 h0
  have h16 : ¬ p true 1 5 := fun t => c745 h t h5 h14 _x37 h0 _x42
  have h17 : ¬ p true 0 1 := fun t => c143 h h8 t h5 h14 _x37 h0
  exact c4316 h h9 h17 h16 h15 h14 _x40 h5 h6 h7 _x37 _x38 h8
theorem c4336 (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c4328 h t _x37 _x20 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h3 h1 h8
  have h10 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h8 h1 h3
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : ¬ p true 4 5 := fun t => c4332 h t _x37 _x20 _x5 _x4 _x3 _x2 _x1
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 1 2 := fun t => c28 h _x3 _x1 t h8 h14 h3
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c777 h h11 h16 t h4 h0 _x37
  have h18 : ¬ p false 1 6 := fun t => c4333 h t _x37 _x20 _x5 _x4 _x3 _x2 _x1
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c4335 h t h19 h13 h10 h9 h8 _x37 _x20 h2 h4 h5 _x4 _x3 _x1)
  have h21 : ¬ p false 2 6 := fun t => c700 h _x4 _x3 h20 t h1 h14
  have h22 : ¬ p false 5 6 := fun t => c704 h _x4 _x3 h20 t h1 h8
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1364 h h15 h9 h10 t h5 h21 _x20 h22)
  have h25 : ¬ p true 0 3 := fun t => c243 h h6 t _x37 h12 h16 h23
  have h26 : ¬ p true 0 4 := fun t => c259 h h6 t _x37 h11 h16 h23
  have h27 : ¬ p false 2 3 := fun t => c62 h _x4 _x1 h24 h3 t h8
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h27 t)
  have h29 : ¬ p true 1 5 := fun t => c745 h t h16 h28 _x37 h0 h4
  have h30 : ¬ p true 0 1 := fun t => c143 h h6 t h16 h28 _x37 h0
  exact c3206 h h30 h26 h25 h2 h29 h12 h28 h13 h0 h17 h11
theorem c4337 (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 _x40 _x42
  have h1 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 _x40 _x42
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 _x14 t h3 h2
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c475 h _x27 t _x34 _x28 h5 _x42
  have h7 : ¬ p true 0 5 := fun t => c491 h _x27 t h5 _x28 _x34 _x41
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c1011 h h0 h1 h6 h7 _x29 t _x37 _x38)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c1008 h h0 h1 h6 h7 _x29 _x37 _x38 t)
  exact c753 h _x30 _x28 h8 h9 _x42 _x40
theorem c4338 (_x34 : p true 2 4) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 4 := fun t => c52 h _x2 _x1 t h1 h0 _x14
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 1 2 := fun t => c30 h _x4 _x1 t _x14 h0 h1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c4337 h t _x34 _x40 h3 h5 _x37 _x41 _x14 _x38 _x42 _x27 _x4 _x2)
  have h7 : ¬ p true 3 6 := fun t => c761 h h6 h5 _x34 _x40 _x42 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h8 h0 _x14
  have h10 : ¬ p false 2 6 := fun t => c720 h _x5 _x4 h1 h8 t _x14
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h13 : ¬ p true 2 3 := fun t => c791 h h11 h6 t _x34 _x40 _x42
  have h14 : ¬ p true 1 5 := fun t => c3929 h t h12 h5 _x40 _x34 h7 h3 _x38 h11 _x41 _x42
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  exact c58 h _x4 _x1 h16 _x14 h15 h1
theorem c4340 (_x18 : ¬ p false 3 6) (_x10 : ¬ p false 1 5) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1363 h _x7 _x8 _x9 _x10 _x6 _x18 _x20 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1366 h _x7 _x8 _x9 _x10 _x6 t _x18 _x20)
  exact c666 h _x4 _x2 h1 h0 _x17 _x16
theorem c4341 (_x13 : p false 2 4) (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 3 4 := fun t => c4336 h t _x20 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c52 h _x2 _x1 t h4 h1 h2
  have h6 : ¬ p false 1 2 := fun t => c30 h _x4 _x1 t h2 h1 h4
  have h7 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h8 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h1 h2 _x13
  have h9 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t h2 _x13 h4
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c4340 h t h9 h8 h5 h6 h4 _x20 h1 h7 _x4 _x2)
  have h11 : ¬ p false 2 6 := fun t => c720 h _x5 _x4 h4 h10 t h2
  have h12 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 h2 t h10 h4
  exact c1364 h h6 h8 h5 h9 h7 h11 _x20 h12
theorem c4342 (_x18 : ¬ p false 3 6) (_x8 : ¬ p false 1 3) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x9 : ¬ p false 1 4) (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 0 3 := fun t => c227 h h1 t h3 h2 _x34 h0
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c4340 h _x18 t _x8 _x9 _x7 _x16 _x20 h7 _x6 _x4 _x2)
  have h10 : ¬ p true 0 4 := fun t => c255 h h1 t _x34 h2 h3 h8
  have h11 : ¬ p true 2 5 := fun t => c825 h h6 h3 h8 _x42 t _x34
  have h12 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 h9 h5 _x16 t
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c793 h t h3 h13 _x34 h0 _x42
  exact c3207 h h10 h4 _x38 h14 h6 h13 h8 _x34 _x40 h0 h11 h3
theorem c4343 (_x20 : ¬ p false 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p true 3 4 := fun t => c4336 h t _x20 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 1 2 := fun t => c30 h _x4 _x1 t h0 h2 h8
  have h10 : ¬ p false 1 4 := fun t => c52 h _x2 _x1 t h8 h2 h0
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : ¬ p false 2 4 := fun t => c4341 h t _x20 _x5 _x4 _x3 _x2 _x1
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c4338 h h14 t h7 h6 h0 h1 h3 h5 _x5 _x4 _x2 _x1
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h8 h16 h0
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c227 h h5 t h18 h11 h14 h6
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c4342 h t h17 h15 h14 h10 h9 h8 _x20 h1 h3 h4 _x4 _x2 _x1)
  have h21 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h20 h2 h0
  have h22 : ¬ p false 2 6 := fun t => c720 h _x5 _x4 h8 h20 t h0
  have h23 : ¬ p false 5 6 := fun t => c654 h _x4 _x2 h0 t h20 h8
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c1364 h h9 h17 h10 t h4 h22 _x20 h23)
  have h26 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 h25 h16 h8 t
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  have h28 : ¬ p true 2 5 := fun t => c797 h h12 h18 h27 t h3 h6
  have h29 : ¬ p true 0 1 := fun t => c155 h h5 t h18 h27 h14 h6
  have h30 : ¬ p true 1 5 := fun t => c793 h t h18 h27 h14 h6 h3
  have h31 : ¬ p true 0 4 := fun t => c257 h h5 t h14 h27 h18 h24
  exact c3206 h h29 h31 h19 h1 h30 h12 h27 h15 h6 h28 h18
theorem c4344 (_x7 : p false 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c4343 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h2 h1 t h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 h1 h2 t h3
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 h1 h2 _x7 t
  have h12 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h2 h1 t
  have h13 : ¬ p false 1 3 := fun t => c4312 h _x7 t _x5 _x4 _x3 _x2 _x1
  have h14 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 h3 t _x7 h2
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c8 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c4321 h h6 t h14 h12 _x7 h4 h11 h16 _x34 _x37 h1 h8 h9 _x4 _x3)
  have h19 : ¬ p true 0 3 := fun t => c231 h h10 t h16 h15 _x34 h7
  have h20 : ¬ p true 2 5 := fun t => c825 h h15 h16 h5 h8 t _x34
  have h21 : ¬ p true 1 5 := fun t => c805 h t h16 _x37 _x34 h7 h8
  have h22 : ¬ p true 0 1 := fun t => c159 h h10 t h16 _x37 _x34 h7
  have h23 : ¬ p true 0 2 := fun t => c211 h h10 t _x34 h15 h16 h5
  have h24 : ¬ p false 2 3 := fun t => c24 h _x4 _x1 _x7 t h1 h18
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 4 5 := fun t => c791 h h17 h16 h25 _x34 t h8
  have h27 : ¬ p true 0 4 := fun t => c257 h h10 t _x34 h25 h16 h17
  exact c1111 h h22 h23 h19 h27 h21 h20 h0 h26
theorem c4345 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4344 h t _x34 _x37 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c4343 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 h3 h4 t h5
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h4 h3 t h5
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h10 : ¬ p true 1 3 := fun t => c789 h t h1 h7 h9 _x40 _x37
  exact c4314 h h8 _x40 h10 _x34 _x37 _x5 _x4 _x3 _x2 _x1
theorem c4346 (_x29 : p true 1 3) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c245 h _x27 t _x37 _x34 _x28 _x32
  have h1 : ¬ p true 0 4 := fun t => c259 h _x27 t _x37 _x29 _x28 _x36
  have h2 : ¬ p true 2 5 := fun t => c803 h _x32 _x29 _x37 _x34 t _x42
  have h3 : ¬ p true 0 2 := fun t => c215 h _x27 t _x34 _x37 _x29 _x32
  exact c1111 h _x22 h3 h0 h1 _x31 h2 _x38 _x40
theorem c4347 (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c4343 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h2 h1 t h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 h1 h2 t h3
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p false 1 2 := fun t => c4344 h t _x34 _x37 _x5 _x4 _x3 _x2 _x1
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c757 h t h12 _x34 _x37 h5 h8
  have h14 : ¬ p true 0 1 := fun t => c147 h h10 t h12 _x34 _x37 h5
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h16 : ¬ p false 1 6 := fun t => c452 h _x4 _x2 h2 h15 t h3
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c4345 h t _x34 _x37 _x5 _x4 _x3 _x2 _x1
  have h19 : ¬ p true 1 3 := fun t => c4346 h t h18 h17 h14 h13 h12 _x34 _x37 h7 h0 h8 h10
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h19)
  have h21 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h2 h1 h20 t
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c3903 h h18 h7 h20 _x34 h5 h22 h0 h17 h8 t h12 _x4 _x2 _x1)
  exact c775 h h22 h12 h23 h8 h5 _x37
theorem c4348 (_x40 : p true 4 5) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 1 2 := fun t => c789 h _x29 t _x36 _x42 _x40 _x37
  have h2 : ¬ p true 2 5 := fun t => c807 h _x32 _x29 _x37 _x40 t _x36
  have h3 : ¬ p true 0 1 := fun t => c503 h _x27 t _x29 _x37 _x40 _x42
  have h4 : ¬ p true 0 5 := fun t => c621 h _x27 t _x40 _x37 _x29 _x32
  have h5 : ¬ p true 0 3 := fun t => c551 h _x27 t _x29 _x30 _x40 _x42
  have h6 : ¬ p true 2 3 := fun t => c801 h _x30 _x29 t _x36 _x42 _x40
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c961 h h3 h5 t h4 h1 h6 _x34 h2)
  have h9 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 _x17 t h7 h0
  have h10 : ¬ p true 1 5 := fun t => c603 h _x27 h8 _x40 t _x29 _x39
  exact c10 h h9 h10
theorem c4349 (_x37 : p true 3 4) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c4343 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h2 h1 t h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 h1 h2 t h3
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c4347 h t _x37 _x5 _x4 _x3 _x2 _x1
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h1 h2 h12
  have h14 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h12 h2 h1
  have h15 : ¬ p false 1 6 := fun t => c422 h _x5 _x1 t h3 h12 h2
  have h16 : ¬ p false 5 6 := fun t => c644 h _x3 _x2 h12 h3 t h1
  have h17 : p true 1 3 := Classical.byContradiction (fun t => c8 h h13 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h20 : ¬ p true 4 5 := fun t => c4348 h t h19 h18 h17 h11 _x37 h5 h7 h1 h8 h10 _x4 _x3
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 1 2 := fun t => c28 h _x3 _x1 t h12 h21 h1
  have h23 : p true 1 2 := Classical.byContradiction (fun t => c7 h h22 t)
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1365 h h22 h13 h14 t h9 h6 h4 h16)
  have h25 : ¬ p true 2 5 := fun t => c4287 h _x37 h23 h5 h11 h7 t h1 h8 _x5 _x3 _x2 _x1
  have h26 : ¬ p false 2 3 := fun t => c66 h _x3 _x1 h24 h21 h12 t
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h26 t)
  have h28 : ¬ p true 0 1 := fun t => c171 h h10 t h18 _x37 h27 h7
  have h29 : ¬ p true 1 5 := fun t => c837 h t h18 _x37 h27 h7 h8
  exact c3902 h h28 h29 h27 _x37 h20 h7 h5 h18 h0 h19 h25 h23
theorem c4350 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 1 3 := fun t => c761 h t _x28 _x34 _x40 _x42 _x39
  have h2 : ¬ p true 2 3 := fun t => c753 h _x30 _x28 t _x39 _x42 _x40
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h4 : ¬ p true 1 5 := fun t => c3898 h _x37 t _x28 h2 _x40 h1 _x36 _x34 _x30 _x38 _x32 _x42
  have h5 : ¬ p false 1 5 := fun t => c98 h _x4 _x2 _x14 t h3 h0
  exact c10 h h5 h4
theorem c4351 (_x34 : p true 2 4) (_x32 : p true 1 6) (_x21 : ¬ p false 5 6) (_x37 : ¬ p true 3 4) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 4 := fun t => c52 h _x2 _x1 t h1 h0 _x14
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 1 2 := fun t => c30 h _x4 _x1 t _x14 h0 h1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 4 5 := fun t => c4350 h t _x34 _x32 h3 h5 _x37 h6 h7 _x14 _x38 _x42 _x4 _x2
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h1 h10 _x14
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c1365 h h4 h11 h2 t _x6 _x15 _x18 _x21)
  have h14 : ¬ p true 0 4 := fun t => c255 h h8 t _x34 h5 h12 h6
  have h15 : ¬ p true 0 3 := fun t => c231 h h8 t h12 h3 _x34 h7
  have h16 : ¬ p true 2 5 := fun t => c825 h h3 h12 h6 _x42 t _x34
  have h17 : ¬ p true 0 2 := fun t => c211 h h8 t _x34 h3 h12 h6
  have h18 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 h13 h10 h1 t
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 1 5 := fun t => c829 h t h3 _x34 h19 h6 _x42
  have h21 : ¬ p true 0 1 := fun t => c167 h h8 t h3 _x34 h19 h6
  exact c1111 h h21 h17 h15 h14 h20 h16 _x38 h9
theorem c4352 (_x5 : p false 0 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 5 := fun t => c4239 h t _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4305 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c4343 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 h3 h4 t h5
  have h7 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h4 h3 t h5
  have h8 : ¬ p true 3 4 := fun t => c4349 h t _x5 _x4 _x3 _x2 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c30 h _x4 _x1 t h4 h3 h9
  have h11 : ¬ p false 1 4 := fun t => c52 h _x2 _x1 t h9 h3 h4
  have h12 : ¬ p false 1 6 := fun t => c542 h _x5 _x1 t h5 h9 h3
  have h13 : ¬ p false 5 6 := fun t => c656 h _x3 _x2 h4 t h5 h9
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p true 2 4 := fun t => c4351 h t h14 h13 h8 h7 h6 h4 h2 h1 h0 _x4 _x2 _x1
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h3 h4 h16
  have h18 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h3 h9 h16
  exact c1365 h h10 h17 h11 h18 h0 h6 h7 h13
theorem c4353 (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 _x34 _x37 _x39
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c703 h _x26 t _x39 _x41 _x34 _x35
  have h3 : ¬ p true 0 2 := fun t => c643 h _x26 t _x34 _x41 _x39 _x38
  have h4 : ¬ p true 2 3 := fun t => c2953 h _x34 _x36 t _x35 _x37 _x38 _x41 _x40 _x39
  have h5 : ¬ p true 0 4 := fun t => c721 h _x26 t _x37 _x39 _x36 _x35
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p false 1 5 := fun t => c354 h h1 _x3 h6 _x7 t _x21
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c857 h t h8 _x38 _x37 _x34 _x36
  have h10 : ¬ p true 1 4 := fun t => c833 h h8 t _x34 _x36 _x39 _x38
  exact c3018 h h5 h9 h3 h0 h10 _x29 h2 _x38 _x34 _x39 _x41
theorem c4354 (_x33 : p true 2 3) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c703 h _x26 t _x39 _x41 _x34 _x35
  have h1 : ¬ p true 0 2 := fun t => c643 h _x26 t _x34 _x41 _x39 _x38
  have h2 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 _x34 _x37 _x39
  have h3 : ¬ p true 1 6 := fun t => c851 h t _x31 _x35 _x33 _x37 _x41
  have h4 : ¬ p true 0 4 := fun t => c729 h _x26 t _x41 _x39 _x33 _x35
  have h5 : ¬ p true 1 4 := fun t => c849 h _x31 t _x41 _x39 _x33 _x35
  exact c3018 h h4 h3 h1 h2 h5 _x29 h0 _x38 _x34 _x39 _x41
theorem c4355 (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 _x34 _x37 _x39
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 2 6 := fun t => c4353 h t _x29 _x39 _x40 _x7 _x21 _x38 _x41 _x35 _x34 _x37 _x26 _x3
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h4 _x21 t h2
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c4354 h t h6 _x29 _x39 _x38 _x41 _x35 _x34 _x37 _x26
  have h8 : ¬ p false 2 3 := fun t => c252 h h1 _x4 _x9 h2 t h4
  exact c12 h h8 h7
theorem c4356 (_x39 : p true 3 6) (_x40 : p true 4 5) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 _x34 _x37 _x39
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c4355 h t _x39 _x40 _x9 _x7 _x21 _x38 _x41 _x35 _x34 _x37 _x26 _x4 _x3 _x2)
  have h3 : ¬ p true 1 5 := fun t => c823 h t h2 _x39 _x41 _x34 _x35
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c354 h h1 _x3 t _x7 h4 _x21
  have h6 : ¬ p false 2 6 := fun t => c464 h _x4 _x2 t _x21 h4 _x9
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  exact c2953 h _x34 h8 h7 _x35 _x37 _x38 _x41 _x40 _x39
theorem c4357 (_x40 : p true 4 5) (_x9 : p false 1 4) (_x2 : p false 0 2) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4356 h t _x40 _x9 _x7 _x21 _x38 _x41 _x35 _x34 _x37 _x26 _x4 _x3 _x2
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p false 2 6 := fun t => c248 h _x4 _x3 h1 t _x7 _x9
  have h3 : ¬ p false 1 5 := fun t => c316 h _x3 _x2 _x7 t _x21 h1
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h6 : ¬ p true 0 6 := fun t => c737 h t _x26 _x38 _x37 _x34 h4
  have h7 : ¬ p true 1 2 := fun t => c783 h h5 t h4 _x41 _x37 _x38
  have h8 : ¬ p true 1 3 := fun t => c809 h h5 t _x37 _x41 h4 _x35
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h10 : ¬ p false 2 3 := fun t => c250 h h9 _x4 _x9 _x7 t h1
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c847 h h5 t _x41 h4 h11 _x38
  have h13 : ¬ p true 0 4 := fun t => c727 h _x26 t _x41 h4 h11 _x38
  exact c2087 h _x26 h11 h6 h12 h7 h8 h13 h4 _x37 _x38 _x40 _x41
theorem c4358 (_x9 : p false 1 4) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 4 5 := fun t => c4357 h t _x9 _x2 _x7 _x21 _x38 _x41 _x35 _x34 _x37 h1 _x4 _x3
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c430 h t _x2 _x7 _x9 h3 _x21
  have h5 : ¬ p false 3 6 := fun t => c520 h _x3 _x1 _x9 h3 _x21 t
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  exact c733 h h6 h1 _x35 _x34 _x37 h7
theorem c4359 (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 1 6 := fun t => c831 h t h2 _x34 h0 h1 _x39
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 4 5 := fun t => c440 h _x4 _x2 _x7 h4 _x21 t
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 0 6 := fun t => c733 h t h7 h0 _x34 _x37 _x39
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 2 6 := fun t => c4353 h t _x29 _x39 h6 _x7 _x21 h1 h10 h0 _x34 _x37 h7 _x3
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c258 h h9 _x4 t h11 _x7 h13
  have h15 : ¬ p false 1 5 := fun t => c344 h _x3 _x2 h13 _x21 t h11
  have h16 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 h11 h4 h13 t
  exact c1766 h _x9 h16 h14 _x20 _x5 h15 _x14 _x17
theorem c4360 (_x18 : ¬ p false 3 6) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 0 6 := fun t => c733 h t h4 h3 _x34 _x37 h5
  have h7 : ¬ p true 1 6 := fun t => c831 h t h0 _x34 h3 h1 h5
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : ¬ p false 4 5 := fun t => c440 h _x4 _x2 _x7 h9 _x21 t
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c4359 h t h5 _x9 _x7 _x21 _x17 _x20 _x14 _x34 _x37 _x5 _x4 _x3 _x2)
  have h12 : ¬ p true 1 5 := fun t => c823 h t h11 h5 h2 _x34 h3
  have h13 : ¬ p true 2 6 := fun t => c813 h h0 h11 h1 h3 t h2
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : ¬ p false 2 4 := fun t => c474 h h8 _x4 t _x7 h14 _x21
  have h17 : ¬ p false 2 3 := fun t => c354 h h8 _x3 t _x7 h14 _x21
  have h18 : ¬ p false 1 3 := fun t => c344 h _x3 _x2 h15 _x21 h14 t
  exact c1612 h h18 h17 _x17 _x18 _x9 h16 h10 _x20
theorem c4361 (_x8 : p false 1 3) (_x6 : p false 0 6) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t _x7 _x8 _x18
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c1766 h _x9 h3 t _x20 _x5 _x10 _x14 _x17)
  have h5 : ¬ p false 2 6 := fun t => c258 h _x6 _x4 h4 _x8 _x7 t
  have h6 : ¬ p false 1 6 := fun t => c198 h _x4 _x2 _x7 t _x18 h4
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  exact c839 h h8 h0 _x37 h1 h2 h7
theorem c4362 (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 _x7 _x11 _x18 t
  have h1 : ¬ p false 2 4 := fun t => c246 h _x4 _x3 _x18 _x11 _x7 t
  exact c1766 h _x9 h1 h0 _x20 _x5 _x10 _x14 _x17
theorem c4363 (_x7 : p false 1 2) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 1 4 := fun t => c4358 h t _x7 _x21 h0 h1 h2 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c4360 h t h5 _x7 _x21 _x17 _x20 _x14 _x34 _x37 h3 _x4 _x3 _x2)
  have h8 : ¬ p false 1 5 := fun t => c316 h _x3 _x2 _x7 t _x21 h7
  have h9 : ¬ p false 1 6 := fun t => c4362 h t h8 h7 h5 _x7 _x17 _x20 _x14 h3 _x4 _x3 _x2
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c497 h t h4 h2 _x34 h6 h10
  have h12 : ¬ p true 1 3 := fun t => c811 h h10 t h0 h2 _x34 h1
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  exact c4361 h h14 h13 h8 h7 h5 _x7 _x17 _x20 _x14 _x37 h3 _x4 _x2
theorem c4364 (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 6 := fun t => c767 h t h2 h1 h0 _x37 _x41
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p true 0 6 := fun t => c733 h t _x26 h1 _x34 _x37 _x39
  have h6 : ¬ p true 1 4 := fun t => c769 h t h2 h1 h0 _x39 _x41
  have h7 : ¬ p true 1 5 := fun t => c763 h t h2 _x34 _x41 _x39 h0
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h11 : ¬ p false 2 6 := fun t => c464 h _x4 _x2 t _x21 h10 h9
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c3371 h h10 _x14 t _x17 h9 _x21 _x7 h8 _x4 _x3 _x2)
  have h13 : ¬ p false 2 3 := fun t => c322 h h8 _x2 t h12 h10 _x21
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h15 : ¬ p false 4 5 := fun t => c560 h _x4 _x3 h12 h4 _x21 t
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  exact c2953 h _x34 h14 h16 h1 _x37 h0 _x41 h17 _x39
theorem c4365 (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 6 := fun t => c767 h t h2 _x35 h1 _x37 _x41
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : ¬ p false 2 3 := fun t => c208 h _x4 _x2 t h0 h4 _x9
  have h8 : ¬ p false 1 5 := fun t => c584 h _x4 _x3 h0 h5 t _x9
  have h9 : ¬ p false 4 5 := fun t => c520 h _x3 _x1 _x9 t h5 h0
  have h10 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t _x9 h4 h0
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c1516 h _x7 h7 h10 t h6 h8 _x17 h9)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h15 : ¬ p true 2 6 := fun t => c783 h h12 h2 t _x41 _x37 h1
  have h16 : ¬ p false 1 3 := fun t => c222 h _x4 _x2 h13 h0 t _x9
  have h17 : ¬ p true 1 3 := fun t => c3627 h _x39 h12 h2 _x35 h14 h11 _x34 _x37 h3 t _x42 h15
  exact c8 h h16 h17
theorem c4366 (_x10 : p false 1 5) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x9 : ¬ p false 1 4) (_x39 : ¬ p true 3 6) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x7 : ¬ p false 1 2) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p false 2 3 := fun t => c296 h _x2 _x1 _x10 h4 h1 t
  have h10 : ¬ p false 3 4 := fun t => c534 h _x4 _x1 _x10 h4 h1 t
  have h11 : ¬ p false 4 5 := fun t => c580 h _x4 _x3 h1 h2 _x10 t
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c1462 h _x7 h9 _x14 t _x9 h10 h11 _x20)
  have h14 : ¬ p true 0 4 := fun t => c131 h h8 t h0 h3 h12 _x38
  have h15 : ¬ p false 1 3 := fun t => c344 h _x3 _x2 h13 h4 _x10 t
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c1160 h _x22 _x23 _x24 h14 _x32 t _x39 _x42)
  have h17 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  exact c813 h h0 h17 _x38 h6 h16 h5
theorem c4367 (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 1 2 := fun t => c4363 h t h5 _x17 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c767 h t h7 h2 h0 _x37 h1
  have h9 : ¬ p true 0 1 := fun t => c27 h h4 t h7 _x34 _x37 h0
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : ¬ p true 3 6 := fun t => c4364 h t h6 h5 _x17 h1 _x14 _x34 _x37 h4 _x4 _x3 _x2
  have h12 : ¬ p false 1 4 := fun t => c4365 h t h11 h6 _x42 _x17 h1 h2 _x34 _x37 _x4 _x3 _x2 _x1
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 0 6 := fun t => c495 h t h4 h2 h7 h13 h1
  have h15 : ¬ p true 0 3 := fun t => c123 h h4 t _x37 h13 h7 h2
  have h16 : ¬ p true 0 2 := fun t => c75 h h4 t h7 h13 _x37 h0
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h18 : ¬ p false 1 5 := fun t => c4366 h t h16 h15 h12 h11 h9 h8 h6 _x42 h0 _x20 _x14 _x4 _x3 _x2 _x1
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c783 h h19 h7 t h1 _x37 h0
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c1160 h h9 h16 h15 t h8 h20 h11 _x42)
  have h23 : ¬ p true 2 3 := fun t => c3611 h h16 h9 h13 h11 _x37 _x34 h8 h19 t _x42 h20 h2 h7
  have h24 : ¬ p true 1 3 := fun t => c135 h h4 h22 _x34 h7 t h0
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h26 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h24)
  have h27 : ¬ p false 2 4 := fun t => c256 h h17 _x4 t h25 h26 h10
  have h28 : ¬ p false 3 4 := fun t => c178 h _x4 _x1 h10 h21 h25 t
  exact c1766 h h12 h27 h28 _x20 h3 h18 _x14 _x17
theorem c4368 (_x10 : p false 1 5) (_x6 : p false 0 6) (_x19 : p false 4 5) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 _x10 _x19
  have h1 : ¬ p false 2 6 := fun t => c482 h _x6 _x4 _x19 _x10 _x7 t
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c2988 h _x42 _x34 h2 _x41 h3 _x39 _x38 _x37 _x35
theorem c4369 (_x39 : p true 3 6) (_x9 : p false 1 4) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 4 5 := fun t => c2317 h h1 _x37 _x38 _x39 t _x41 _x42
  have h3 : ¬ p true 0 6 := fun t => c733 h t h1 _x35 _x34 _x37 _x39
  have h4 : ¬ p true 0 2 := fun t => c637 h h1 t _x34 _x37 _x39 _x42
  have h5 : ¬ p true 0 3 := fun t => c703 h h1 t _x39 _x41 _x34 _x35
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h8 : ¬ p true 1 3 := fun t => c3114 h _x34 _x39 h2 _x41 _x35 t _x7 h7 _x4 _x3 _x2
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c4368 h t h7 h6 _x39 _x7 _x42 _x38 _x41 _x35 _x34 _x37 _x4 _x3
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c757 h h11 t _x34 _x37 _x39 _x42
  have h13 : ¬ p true 1 6 := fun t => c853 h t h11 _x35 _x34 _x37 _x39
  have h14 : ¬ p true 2 3 := fun t => c4354 h t h11 h8 _x39 _x38 _x41 _x35 _x34 _x37 h1
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 2 6 := fun t => c2152 h h0 _x3 h15 _x7 _x1 h7 _x2 h16 h9 _x9 t
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c721 h h1 t _x37 _x39 h18 _x35
  have h20 : ¬ p true 1 4 := fun t => c833 h h11 t _x34 h18 _x39 _x38
  exact c905 h h4 h5 h19 h3 h12 h8 h20 h13
theorem c4370 (_x9 : p false 1 4) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 3 6 := fun t => c4369 h t _x9 _x7 _x42 _x38 _x41 _x35 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c248 h _x4 _x3 h3 t _x7 _x9
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c685 h h1 t _x37 _x34 h5 _x42
  have h7 : ¬ p true 0 6 := fun t => c737 h t h1 _x38 _x37 _x34 h5
  have h8 : ¬ p true 0 2 := fun t => c663 h h1 t h5 _x41 _x37 _x38
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h10 : ¬ p false 2 3 := fun t => c250 h h9 _x4 _x9 _x7 t h3
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c727 h h1 t _x41 h5 h11 _x38
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c2995 h t h8 h12 h6 _x42 _x41 h5 _x34 _x38 _x37 _x35 h11)
  have h14 : ¬ p true 1 2 := fun t => c765 h h13 t _x34 _x41 _x42 _x38
  have h15 : ¬ p true 1 5 := fun t => c805 h t h13 _x37 _x34 h5 _x42
  have h16 : ¬ p true 1 6 := fun t => c803 h t h13 _x37 _x34 _x35 _x42
  have h17 : ¬ p true 1 4 := fun t => c817 h t h13 _x38 _x42 h5 _x34
  exact c903 h h8 h6 h12 h7 h14 h17 h15 h16
theorem c4371 (_x39 : p true 3 6) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 4 5 := fun t => c2317 h h2 _x37 h1 _x39 t _x41 _x42
  have h4 : ¬ p true 0 6 := fun t => c733 h t h2 _x35 _x34 _x37 _x39
  have h5 : ¬ p true 1 3 := fun t => c825 h h0 t _x39 _x42 _x35 _x34
  have h6 : ¬ p true 1 6 := fun t => c831 h t h0 _x34 _x35 h1 _x39
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h11 : ¬ p false 1 5 := fun t => c4368 h t h8 h7 _x39 _x7 _x42 h1 _x41 _x35 _x34 _x37 _x4 _x3
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p false 2 6 := fun t => c2282 h _x4 _x9 _x21 _x17 _x3 _x5 h10 _x7 h11 h9 h8 t
  have h14 : ¬ p true 2 6 := fun t => c833 h h12 h0 _x34 t _x39 h1
  exact c15 h h13 h14
theorem c4372 (_x36 : p true 2 6) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 0 6 := fun t => c737 h t h3 h1 _x37 _x34 _x36
  have h5 : ¬ p true 1 3 := fun t => c817 h h0 t h1 _x42 _x36 _x34
  have h6 : ¬ p true 1 6 := fun t => c839 h t h0 _x37 h1 h2 _x36
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h10 : ¬ p false 2 4 := fun t => c254 h h7 _x4 t _x7 h8 _x18
  have h11 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 _x7 h9 _x18 t
  exact c1763 h _x9 h10 h11 _x20 _x5 _x14 _x17 _x21
theorem c4373 (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4367 h t _x17 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : ¬ p false 5 6 := fun t => c4363 h _x7 t _x17 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : ¬ p false 1 4 := fun t => c4370 h t _x7 h0 h1 h2 h3 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : ¬ p true 3 6 := fun t => c4371 h t h6 h5 _x7 h0 _x17 h2 h3 _x34 _x37 h4 _x4 _x3
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c4372 h t h8 h6 h5 _x7 h0 _x17 _x20 _x14 _x34 _x37 h4 _x4 _x2
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 h10 h8 t
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c1763 h h6 t h11 _x20 h4 _x14 _x17 h5)
  have h13 : ¬ p false 1 3 := fun t => c162 h _x4 _x1 t h8 h10 h12
  have h14 : ¬ p false 1 6 := fun t => c246 h _x4 _x3 h8 t _x7 h12
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h13 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  exact c803 h h16 h15 _x37 _x34 h3 h0
theorem c4374 (_x39 : p true 3 6) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c755 h t _x28 _x34 _x37 _x38 _x42
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 1 3 := fun t => c765 h t _x28 _x34 _x41 _x42 _x38
  have h3 : ¬ p true 4 5 := fun t => c2317 h _x26 _x37 _x38 _x39 t _x41 _x42
  have h4 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 _x34 _x37 _x39
  have h5 : ¬ p true 0 2 := fun t => c637 h _x26 t _x34 _x37 _x39 _x42
  have h6 : ¬ p true 0 3 := fun t => c703 h _x26 t _x39 _x41 _x34 _x35
  have h7 : ¬ p true 1 4 := fun t => c769 h t _x28 _x35 _x38 _x39 _x41
  have h8 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 _x39 _x42
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c3018 h t h0 h5 h4 h7 h2 h6 _x38 _x34 _x39 _x41)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h12 : ¬ p false 2 6 := fun t => c460 h _x4 _x2 t h1 h11 h9
  have h13 : ¬ p true 2 6 := fun t => c721 h _x26 h10 _x37 _x39 t _x35
  exact c15 h h12 h13
theorem c4375 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 3 := fun t => c208 h _x4 _x2 t _x18 _x11 _x9
  have h2 : ¬ p false 2 6 := fun t => c222 h _x4 _x2 t _x18 h0 _x9
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h5 : ¬ p true 0 2 := fun t => c625 h _x26 t h3 _x37 _x41 _x42
  have h6 : ¬ p true 0 3 := fun t => c673 h _x26 t h3 _x34 _x41 _x42
  have h7 : ¬ p true 0 4 := fun t => c727 h _x26 t _x41 h4 h3 _x38
  exact c2995 h _x29 h5 h7 h6 _x42 _x41 h4 _x34 _x38 _x37 _x35 h3
theorem c4376 (_x17 : ¬ p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4367 h t _x17 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 2 := fun t => c4373 h t _x17 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c755 h t h7 _x34 _x37 h4 h5
  have h9 : ¬ p true 1 3 := fun t => c765 h t h7 _x34 h0 h5 h4
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h12 : ¬ p true 3 6 := fun t => c4374 h t h7 h5 h4 h0 h1 _x34 _x37 h3 _x4 _x2
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c4375 h t h13 h10 h9 h5 h4 h0 h1 _x34 _x37 h3 _x4 _x2
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c787 h h15 h7 t h5 h4 _x37
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c4138 h h10 h17 t h0 h1 h5 _x4 _x3 _x2 _x1
  have h19 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 h11 h10 h17 t
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c1763 h h14 h19 h18 _x20 h2 _x14 _x17 t)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c1766 h h14 h19 h18 _x20 h2 t _x14 _x17)
  exact c344 h _x3 _x2 h17 h20 h21 h11
theorem c4377 (_x7 : p false 1 2) (_x6 : p false 0 6) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 3 := fun t => c310 h _x6 _x2 _x7 t _x17 _x21
  have h1 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 _x7 t _x21 _x17
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c811 h h3 h2 _x38 _x35 _x34 _x41
theorem c4378 (_x39 : p true 3 6) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 _x34 _x37 _x39
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c4377 h t h1 _x38 _x21 _x17 _x41 _x35 _x34 _x3 _x2
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c767 h t h3 _x35 _x38 _x37 _x41
  have h5 : ¬ p true 1 4 := fun t => c769 h t h3 _x35 _x38 _x39 _x41
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  exact c576 h _x4 _x3 _x17 _x21 h6 h7
theorem c4379 (_x7 : p false 1 2) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 _x7 t _x21 _x17
  have h3 : ¬ p false 1 4 := fun t => c4358 h t _x7 _x21 _x38 _x41 _x35 _x34 _x37 _x4 _x3 _x2 _x1
  have h4 : ¬ p false 0 6 := fun t => c4377 h _x7 t _x38 _x21 _x17 _x41 _x35 _x34 _x3 _x2
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  exact c497 h h7 h1 _x35 _x34 h6 h5
theorem c4380 (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c4376 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c4378 h t _x38 h0 h1 h2 h3 _x34 _x37 h5 _x4 _x3 _x2
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c4379 h t _x38 h0 h1 h2 h3 _x34 _x37 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c767 h t h9 h3 _x38 _x37 h2
  have h11 : ¬ p true 0 1 := fun t => c27 h h5 t h9 _x34 _x37 _x38
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : ¬ p false 4 5 := fun t => c540 h _x4 _x1 h12 h7 h1 t
  have h14 : ¬ p false 1 4 := fun t => c576 h _x4 _x3 h1 h0 h12 t
  have h15 : ¬ p false 3 4 := fun t => c546 h _x4 _x1 h12 h0 h1 t
  have h16 : ¬ p false 2 3 := fun t => c308 h _x2 _x1 h12 h0 h1 t
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h18 : ¬ p false 1 5 := fun t => c3342 h t _x14 h13 h16 h15 h14 h1 h12 h8 _x4 _x3 _x2
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h20 : ¬ p true 0 2 := fun t => c75 h h5 t h9 h17 _x37 _x38
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h22 : ¬ p true 2 6 := fun t => c783 h h21 h9 t h2 _x37 _x38
  exact c3611 h h20 h11 h17 h6 _x37 _x34 h10 h21 h19 _x42 h22 h3 h9
theorem c4381 (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x7 : p false 1 2) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x2 : p false 0 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 _x34 _x37 _x39
  have h2 : ¬ p true 1 5 := fun t => c853 h _x32 t _x35 _x34 _x37 _x39
  have h3 : ¬ p true 0 4 := fun t => c721 h _x26 t _x37 _x39 _x36 _x35
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c1093 h _x22 _x24 h3 h1 h2 _x38 t _x42)
  have h6 : ¬ p false 1 3 := fun t => c310 h h4 _x2 _x7 t _x17 h0
  have h7 : ¬ p true 1 3 := fun t => c807 h _x32 t _x37 h5 _x35 _x36
  exact c8 h h6 h7
theorem c4382 (_x7 : p false 1 2) (_x42 : ¬ p true 5 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4380 h t _x42 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c4376 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 _x7 t h1 h2
  have h8 : ¬ p false 2 6 := fun t => c272 h _x3 _x1 _x7 t h1 h2
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h11 : ¬ p true 0 1 := fun t => c423 h h6 t h9 h3 _x34 h4
  have h12 : ¬ p true 0 3 := fun t => c689 h h6 t _x37 h3 h10 h4
  have h13 : ¬ p true 3 6 := fun t => c4381 h t h12 h11 h10 h9 _x7 h0 _x42 h2 h4 _x34 _x37 h6 _x2
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c316 h _x3 _x2 _x7 t h1 h14
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 1 3 := fun t => c809 h h16 t _x37 h3 h10 h4
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 _x7 h18 h2 t
  have h20 : ¬ p false 0 6 := fun t => c310 h t _x2 _x7 h18 h2 h1
  exact c1880 h h5 h15 _x14 h19 h20 h7 h8 _x20
theorem c4383 (_x11 : p false 1 6) (_x24 : ¬ p true 0 3) (_x27 : ¬ p true 0 6) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 1 4 := fun t => c576 h _x4 _x3 _x17 h1 _x11 t
  have h6 : ¬ p false 3 4 := fun t => c546 h _x4 _x1 _x11 h1 _x17 t
  have h7 : ¬ p false 2 3 := fun t => c308 h _x2 _x1 _x11 h1 _x17 t
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : ¬ p true 0 4 := fun t => c729 h h4 t _x41 _x39 h9 h2
  have h11 : ¬ p true 1 5 := fun t => c849 h t h8 _x41 _x39 h9 h2
  have h12 : ¬ p true 0 1 := fun t => c51 h h4 t h8 _x37 h9 h2
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c1093 h h12 _x24 h10 _x27 h11 _x38 t _x42)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h15 : ¬ p true 1 3 := fun t => c773 h t h0 h2 h13 _x41 _x39
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c3342 h h14 _x14 t h7 h6 h5 _x17 _x11 _x7 _x4 _x3 _x2)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  exact c560 h _x4 _x3 h17 _x11 h1 h16
theorem c4384 (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4382 h t _x42 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 3 5 := fun t => c4380 h t _x42 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c4376 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 0 6 := fun t => c733 h t h7 h5 _x34 _x37 _x39
  have h9 : ¬ p true 0 3 := fun t => c703 h h7 t _x39 h4 _x34 h5
  have h10 : ¬ p false 1 6 := fun t => c4383 h t h9 h8 _x39 h0 h2 _x42 h3 h4 _x14 _x37 _x4 _x3 _x2 _x1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c423 h h7 t h11 h4 _x34 h5
  have h13 : ¬ p true 0 4 := fun t => c487 h h7 t h4 h11 h1 h5
  have h14 : ¬ p true 1 5 := fun t => c853 h h11 t h5 _x34 _x37 _x39
  have h15 : ¬ p true 4 5 := fun t => c771 h h11 h1 h5 t _x37 _x39
  exact c1093 h h12 h9 h13 h8 h14 h2 h15 _x42
theorem c4385 (_x11 : p false 1 6) (_x42 : ¬ p true 5 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4384 h t _x42 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c4382 h t _x42 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 3 5 := fun t => c4380 h t _x42 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c4376 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p false 4 5 := fun t => c540 h _x4 _x1 _x11 h1 h6 t
  have h12 : ¬ p false 1 4 := fun t => c576 h _x4 _x3 h6 h5 _x11 t
  have h13 : ¬ p false 3 4 := fun t => c546 h _x4 _x1 _x11 h5 h6 t
  have h14 : ¬ p false 2 3 := fun t => c308 h _x2 _x1 _x11 h5 h6 t
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c1462 h h2 h14 _x14 t h12 h13 h11 _x20)
  have h16 : ¬ p false 1 5 := fun t => c3342 h t _x14 h11 h14 h13 h12 h6 _x11 h2 _x4 _x3 _x2
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h19 : ¬ p false 1 3 := fun t => c280 h _x2 _x1 t h6 h5 h15
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h21 : ¬ p true 0 2 := fun t => c87 h h10 t h18 _x37 h17 h20
  have h22 : ¬ p true 0 1 := fun t => c51 h h10 t h17 _x37 h18 h8
  have h23 : p true 1 3 := Classical.byContradiction (fun t => c8 h h19 t)
  have h24 : ¬ p true 1 6 := fun t => c851 h t h20 h8 h18 _x37 h7
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c3611 h h21 h22 h17 h0 _x37 _x34 h24 h20 h18 _x42 t h8 h3)
  exact c3348 h _x42 h4 h23 h24 _x34 h25 h8 h2 _x4 _x3 _x2 _x1
theorem c4386 (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x38 : ¬ p true 3 5) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 4 := fun t => c487 h _x26 t h1 _x32 h0 h2
  have h4 : ¬ p true 0 1 := fun t => c423 h _x26 t _x32 h1 _x34 h2
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 2 6 := fun t => c280 h _x2 _x1 h6 _x17 _x21 t
  have h8 : ¬ p false 4 5 := fun t => c512 h _x4 _x1 h6 h5 _x21 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c501 h t _x26 h9 _x34 h0 _x32
  have h11 : ¬ p true 0 2 := fun t => c439 h _x26 t h0 _x32 h1 h9
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c1004 h h4 h11 h3 h10 _x29 t _x38 _x39)
  have h14 : ¬ p false 1 4 := fun t => c586 h h12 _x4 t h6 _x17 _x21
  have h15 : ¬ p true 1 5 := fun t => c851 h _x32 t h2 h13 _x37 h1
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c296 h _x2 _x1 h16 _x21 h5 t
  have h18 : ¬ p false 3 4 := fun t => c534 h _x4 _x1 h16 _x21 h5 t
  exact c1462 h _x7 h17 _x14 h7 h14 h18 h8 _x20
theorem c4387 (_x42 : ¬ p true 5 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c4376 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 3 5 := fun t => c4380 h t _x42 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : ¬ p false 1 2 := fun t => c4382 h t _x42 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c4384 h t _x42 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c4385 h t _x42 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c4386 h t h12 h9 h7 h6 h5 h0 _x20 _x14 _x34 _x37 h4 _x4 _x2 _x1)
  have h14 : ¬ p true 2 6 := fun t => c3381 h h1 _x37 h6 h13 _x42 h12 _x34 t h2 h8 _x2 _x1
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c280 h _x2 _x1 t h0 h5 h15
  have h17 : ¬ p false 2 4 := fun t => c696 h _x4 _x3 h0 h5 h15 t
  have h18 : ¬ p false 4 5 := fun t => c660 h _x4 _x2 h15 h10 h0 t
  have h19 : ¬ p false 3 4 := fun t => c666 h _x4 _x2 h15 h5 h0 t
  have h20 : ¬ p false 1 5 := fun t => c292 h _x2 _x1 t h0 h10 h15
  exact c1262 h h7 h16 h20 h11 h17 h19 h18 _x20
theorem c4388 (_x39 : p true 3 6) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c2317 h _x26 _x37 _x38 _x39 t _x41 _x42
  have h1 : ¬ p true 1 3 := fun t => c825 h _x30 t _x39 _x42 _x35 _x34
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  exact c72 h _x4 _x2 _x7 h3 _x17 h2
theorem c4389 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x38 : p true 3 5) (_x17 : p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c314 h t _x2 _x7 _x10 _x17 _x18
  have h1 : ¬ p false 2 6 := fun t => c292 h _x2 _x1 _x10 _x17 _x18 t
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c737 h h2 _x26 _x38 _x37 _x34 h3
theorem c4390 (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 _x7 _x11 _x18 t
  have h1 : ¬ p false 2 4 := fun t => c246 h _x4 _x3 _x18 _x11 _x7 t
  exact c1765 h _x9 h1 h0 _x20 _x5 _x10 _x14 _x21
theorem c4391 (_x7 : p false 1 2) (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4387 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c4376 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c4370 h t _x7 h0 _x38 h2 h3 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : ¬ p false 5 6 := fun t => c4379 h _x7 _x38 t h1 h2 h3 _x34 _x37 _x4 _x3 _x2 _x1
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : ¬ p true 3 6 := fun t => c4388 h t h8 _x7 _x38 h0 h1 h2 h3 _x34 _x37 h5 _x4 _x2
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c4389 h t h10 _x7 _x38 h1 _x34 _x37 h5 _x2 _x1
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p false 1 6 := fun t => c4390 h t h11 h10 h7 h6 _x7 _x20 _x14 h4 _x4 _x3 _x2
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c857 h h14 h12 _x38 _x37 _x34 t
  have h16 : ¬ p true 1 3 := fun t => c811 h h14 t _x38 h3 _x34 h2
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h19 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 h17 h10 t
  have h20 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 h18 h10 h17 t
  exact c1765 h h6 h20 h19 _x20 h4 h11 _x14 h7
theorem c4392 (_x38 : p true 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4387 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c4376 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 1 2 := fun t => c4391 h t _x38 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c755 h t h7 _x34 _x37 _x38 h0
  have h9 : ¬ p true 1 3 := fun t => c765 h t h7 _x34 h2 h0 _x38
  have h10 : ¬ p true 3 6 := fun t => c4374 h t h7 h0 _x38 h2 h3 _x34 _x37 h5 _x4 _x2
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h14 : ¬ p false 1 4 := fun t => c4375 h t h13 h11 h9 h0 _x38 h2 h3 _x34 _x37 h5 _x4 _x2
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c787 h h15 h7 t h0 _x38 _x37
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 h12 h1 t h17
  have h19 : ¬ p false 1 5 := fun t => c340 h _x3 _x2 h17 h11 t h1
  have h20 : ¬ p false 3 4 := fun t => c4138 h h11 h17 t h2 h3 h0 _x4 _x3 _x2 _x1
  have h21 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 h12 h11 h17 t
  exact c1765 h h14 h21 h20 _x20 h4 h19 _x14 h18
theorem c4393 (_x10 : p false 1 5) (_x40 : p true 4 5) (_x11 : p false 1 6) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c326 h _x6 _x2 t _x17 _x10 _x11
  have h1 : ¬ p false 2 6 := fun t => c340 h _x3 _x2 t _x11 _x10 _x17
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c3012 h _x39 _x37 h2 _x35 _x42 _x34 h3 _x41 _x40
theorem c4394 (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c637 h _x26 t _x34 _x37 _x39 _x42
  have h1 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 _x34 _x37 _x39
  have h2 : ¬ p true 0 4 := fun t => c721 h _x26 t _x37 _x39 _x36 _x35
  have h3 : ¬ p true 1 4 := fun t => c841 h _x31 t _x37 _x39 _x36 _x35
  exact c2968 h h3 _x29 _x35 h1 h2 _x24 h0 _x34 _x42 _x40 _x39 _x37
theorem c4395 (_x9 : p false 1 4) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 _x34 _x37 _x39
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : ¬ p true 0 3 := fun t => c703 h _x26 t _x39 _x41 _x34 _x35
  have h3 : ¬ p true 0 2 := fun t => c637 h _x26 t _x34 _x37 _x39 _x42
  have h4 : ¬ p false 4 5 := fun t => c76 h _x3 _x2 _x7 _x9 t _x17
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 1 5 := fun t => c4393 h t h5 _x11 h1 _x39 _x42 _x17 _x41 _x35 _x34 _x37 _x3 _x2
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c853 h t h7 _x35 _x34 _x37 _x39
  have h9 : ¬ p true 1 3 := fun t => c823 h h7 t _x39 _x41 _x34 _x35
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 2 6 := fun t => c4394 h t h9 h7 h5 h2 _x39 _x42 _x35 _x34 _x37 _x26
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c252 h h1 _x4 _x9 h10 t h12
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c709 h _x26 t _x34 h14 _x39 _x42
  have h16 : ¬ p true 1 4 := fun t => c849 h h7 t _x41 _x39 h14 _x35
  exact c2978 h h3 h8 h16 h15 h9 h2 _x42 _x34 _x41 _x39 _x37 _x35 h14
theorem c4396 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 0 6 := fun t => c733 h t h0 h1 _x34 _x37 _x39
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 _x7 _x11 t _x17
  have h6 : ¬ p false 1 4 := fun t => c4395 h t _x11 _x39 _x7 _x42 _x17 h4 h1 _x34 _x37 h0 _x4 _x3 _x2
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c825 h h7 t _x39 _x42 h1 _x34
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 _x7 h9 _x17 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c4393 h t h11 _x11 h3 _x39 _x42 _x17 h4 h1 _x34 _x37 _x3 _x2
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c849 h h13 h7 h4 _x39 t h1
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c260 h h3 _x4 t h15 _x7 _x11
  have h17 : ¬ p false 2 4 := fun t => c256 h h3 _x4 t h15 h9 _x11
  exact c1765 h h6 h17 h16 _x20 _x5 h12 _x14 h5
theorem c4397 (_x18 : ¬ p false 3 6) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 0 6 := fun t => c733 h t h2 h1 _x34 _x37 h3
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c4396 h t h3 _x7 _x42 _x17 _x20 _x14 _x34 _x37 _x5 _x4 _x3 _x2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c803 h h7 t _x37 _x34 h1 _x42
  have h9 : ¬ p true 1 5 := fun t => c853 h h7 t h1 _x34 _x37 h3
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h12 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 _x7 h10 _x17 t
  have h13 : ¬ p false 5 6 := fun t => c310 h h5 _x2 _x7 h10 _x17 t
  have h14 : ¬ p false 3 4 := fun t => c78 h _x4 _x2 _x7 h11 _x17 t
  have h15 : ¬ p false 2 4 := fun t => c126 h _x4 _x3 _x17 h11 _x7 t
  have h16 : ¬ p false 2 6 := fun t => c362 h h5 _x3 _x17 h11 _x7 t
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1812 h t h15 h14 h12 h6 h16 _x18 h13)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h20 : ¬ p false 2 3 := fun t => c88 h _x4 _x2 t _x17 h11 h18
  have h21 : ¬ p true 2 3 := fun t => c3011 h h8 h3 _x42 _x34 h19 h0 h17 _x37 h1 t
  exact c12 h h20 h21
theorem c4398 (_x39 : p true 3 6) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c4397 h t _x7 _x42 _x17 _x20 _x14 _x34 _x37 _x5 _x4 _x3 _x2)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 0 6 := fun t => c733 h t h2 h1 _x34 _x37 _x39
  have h4 : ¬ p false 1 6 := fun t => c4396 h t _x39 _x7 _x42 _x17 _x20 _x14 _x34 _x37 _x5 _x4 _x3 _x2
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : ¬ p false 1 5 := fun t => c314 h h5 _x2 _x7 t _x17 h0
  have h8 : ¬ p true 1 5 := fun t => c853 h h6 t h1 _x34 _x37 _x39
  exact c10 h h7 h8
theorem c4399 (_x9 : p false 1 4) (_x40 : p true 4 5) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c208 h _x4 _x2 t _x18 _x11 _x9
  have h1 : ¬ p false 2 6 := fun t => c248 h _x4 _x3 _x18 t _x7 _x9
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h4 : ¬ p true 0 6 := fun t => c741 h t _x26 _x40 _x37 h2 h3
  have h5 : ¬ p true 0 2 := fun t => c625 h _x26 t h2 _x37 _x41 _x42
  have h6 : ¬ p true 0 3 := fun t => c673 h _x26 t h2 _x34 _x41 _x42
  have h7 : ¬ p true 0 4 := fun t => c717 h _x26 t _x37 h2 h3 _x42
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h9 : ¬ p false 1 5 := fun t => c314 h h8 _x2 _x7 t _x17 _x18
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c745 h h10 t h2 _x37 _x41 _x42
  have h12 : ¬ p true 1 6 := fun t => c851 h t h10 _x35 h2 _x37 _x41
  have h13 : ¬ p true 1 4 := fun t => c837 h h10 t _x37 h2 h3 _x42
  have h14 : ¬ p true 1 3 := fun t => c793 h h10 t h2 _x34 _x41 _x42
  exact c1985 h h5 h13 h14 h11 h7 h6 h2 h12 _x35 _x37 _x41
theorem c4400 (_x11 : p false 1 6) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c4376 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4387 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 3 6 := fun t => c4398 h t _x7 h2 h1 _x20 _x14 _x34 _x37 h0 _x4 _x3 _x2
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c4397 h t _x7 h2 h1 _x20 _x14 _x34 _x37 h0 _x4 _x3 _x2)
  have h5 : ¬ p true 3 5 := fun t => c4392 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h9 : ¬ p false 4 5 := fun t => c540 h _x4 _x1 _x11 h4 h1 t
  have h10 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 _x7 _x11 t h1
  have h11 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 _x7 _x11 h4 t
  have h12 : ¬ p false 2 4 := fun t => c246 h _x4 _x3 h4 _x11 _x7 t
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h14 : ¬ p false 1 4 := fun t => c4399 h t h13 _x11 h4 _x7 h2 h1 h6 h7 _x34 _x37 h8 _x4 _x3 _x2
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c1765 h h14 h12 h11 _x20 h0 t _x14 h10)
  have h17 : ¬ p false 0 6 := fun t => c314 h t _x2 _x7 h16 h1 h4
  have h18 : ¬ p false 2 6 := fun t => c292 h _x2 _x1 h16 h1 h4 t
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : ¬ p true 0 3 := fun t => c683 h h19 t _x37 _x34 h7 h2
  have h22 : ¬ p true 2 3 := fun t => c731 h h19 h8 h7 t _x37 h6
  have h23 : ¬ p true 1 6 := fun t => c497 h h19 h8 h7 _x34 h15 t
  have h24 : ¬ p true 0 1 := fun t => c395 h h19 t h15 _x34 h7 h2
  have h25 : ¬ p true 1 2 := fun t => c495 h h19 h8 h7 t h15 h6
  have h26 : ¬ p true 1 5 := fun t => c493 h h19 h8 t h15 _x34 h20
  exact c1249 h h24 h25 h26 h23 h21 h22 h5 h3
theorem c4401 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c314 h t _x2 _x7 _x10 _x17 _x18
  have h1 : ¬ p false 2 3 := fun t => c88 h _x4 _x2 t _x17 _x10 _x9
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  exact c731 h h2 _x26 _x35 h3 _x37 _x41
theorem c4402 (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p false 2 6 := fun t => c248 h _x4 _x3 _x18 t _x7 _x9
  have h5 : ¬ p false 1 5 := fun t => c4401 h t _x9 _x18 _x7 _x17 h1 h2 _x37 h3 _x4 _x2
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c1880 h _x5 h5 _x14 _x19 t _x11 h4 _x20)
  have h8 : ¬ p true 2 3 := fun t => c851 h h0 h6 h2 t _x37 h1
  have h9 : ¬ p false 2 3 := fun t => c250 h h7 _x4 _x9 _x7 t _x18
  exact c12 h h9 h8
theorem c4403 (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4392 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4387 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c4376 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c4397 h t _x7 h1 h2 _x20 _x14 _x34 _x37 h5 _x4 _x3 _x2)
  have h8 : ¬ p true 3 6 := fun t => c4398 h t _x7 h1 h2 _x20 _x14 _x34 _x37 h5 _x4 _x3 _x2
  have h9 : ¬ p false 1 6 := fun t => c4400 h t _x7 _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c423 h h6 t h10 h3 _x34 h4
  have h12 : ¬ p true 1 3 := fun t => c803 h h10 t _x37 _x34 h4 h1
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 _x7 h13 h2 t
  have h15 : ¬ p false 1 4 := fun t => c4402 h t h14 h9 h7 _x7 h2 _x20 _x14 _x37 h5 _x4 _x3 _x2
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c445 h h6 t _x34 h16 h10 h1
  have h18 : ¬ p true 0 6 := fun t => c497 h t h6 h4 _x34 h16 h10
  have h19 : ¬ p true 2 3 := fun t => c835 h h10 h16 _x37 t h4 h1
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h21 : ¬ p true 2 6 := fun t => c3587 h h18 h17 h11 h19 h10 h8 h16 h12 h0 t h4
  have h22 : ¬ p false 1 5 := fun t => c314 h h20 _x2 _x7 t h2 h7
  have h23 : ¬ p false 5 6 := fun t => c310 h h20 _x2 _x7 h13 h2 t
  have h24 : ¬ p false 2 4 := fun t => c254 h h20 _x4 t _x7 h13 h7
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c1765 h h15 h24 t _x20 h5 h22 _x14 h23)
  exact c150 h _x4 _x1 _x7 h25 h7 h26
theorem c4404 (_x18 : ¬ p false 3 6) (_x7 : ¬ p false 1 2) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 3 := fun t => c777 h t h2 h0 _x42 h1 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 0 6 := fun t => c733 h t _x26 h0 _x34 _x37 h5
  have h7 : ¬ p true 1 5 := fun t => c757 h t h2 _x34 _x37 h5 _x42
  have h8 : ¬ p true 1 4 := fun t => c775 h t h2 h0 _x42 h5 _x37
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : ¬ p false 5 6 := fun t => c586 h h9 _x4 h11 h4 _x17 t
  have h13 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t h11 h10 _x17
  have h14 : ¬ p false 2 3 := fun t => c88 h _x4 _x2 t _x17 h10 h11
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c1562 h _x7 h14 h13 _x14 t _x18 _x20 h12)
  have h16 : ¬ p false 4 5 := fun t => c604 h h9 _x4 t _x17 h4 h15
  have h17 : ¬ p true 4 5 := fun t => c4393 h h10 t h15 h9 h5 _x42 _x17 h1 h0 _x34 _x37 _x3 _x2
  exact c19 h h16 h17
theorem c4405 (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p false 5 6 := fun t => c576 h _x4 _x3 _x17 t _x11 _x9
  have h3 : ¬ p false 2 3 := fun t => c208 h _x4 _x2 t _x18 _x11 _x9
  have h4 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t _x9 _x11 _x18
  have h5 : ¬ p false 2 6 := fun t => c222 h _x4 _x2 t _x18 _x8 _x9
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c1514 h _x7 h3 h4 h5 _x5 t _x19 h2)
  have h9 : ¬ p true 0 6 := fun t => c741 h t h1 h0 _x37 h6 h7
  have h10 : ¬ p false 0 6 := fun t => c590 h t _x4 _x9 h8 _x17 _x18
  exact c6 h h10 h9
theorem c4406 (_x10 : p false 1 5) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x11 : p false 1 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 5 := fun t => c540 h _x4 _x1 _x11 _x18 _x17 t
  have h1 : ¬ p false 2 6 := fun t => c292 h _x2 _x1 _x10 _x17 _x18 t
  have h2 : ¬ p false 2 3 := fun t => c326 h _x6 _x2 t _x17 _x10 _x11
  have h3 : ¬ p false 3 4 := fun t => c598 h _x6 _x4 t _x17 _x10 _x11
  exact c1462 h _x7 h2 _x14 h1 _x9 h3 h0 _x20
theorem c4407 (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c4376 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4387 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 2 := fun t => c4403 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c4404 h t h4 h3 h2 _x20 _x14 _x34 _x37 h1 _x4 _x3 _x2)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h9 : ¬ p true 1 3 := fun t => c777 h t h8 h6 h3 h7 _x37
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : ¬ p true 3 5 := fun t => c4392 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h12 : ¬ p false 4 5 := fun t => c540 h _x4 _x1 _x11 h5 h2 t
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p false 1 4 := fun t => c4405 h t h12 _x11 h5 h10 h4 h2 _x37 h0 _x4 _x3 _x2
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c775 h h15 h8 h6 h3 t _x37
  have h17 : ¬ p true 0 6 := fun t => c495 h t h1 h6 h8 h15 h7
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c4406 h t h18 h14 _x11 h5 h4 h2 _x20 _x14 _x4 _x2 _x1
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c745 h h20 h8 t _x37 h7 h3
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : ¬ p true 2 6 := fun t => c3308 h h21 h20 h8 h16 h3 h15 h7 h13 h11 h9 _x34 t h6
  have h24 : ¬ p false 2 4 := fun t => c256 h h18 _x4 t h22 h10 _x11
  have h25 : ¬ p false 5 6 := fun t => c308 h _x2 _x1 _x11 t h2 h22
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c1765 h h14 h24 t _x20 h0 h19 _x14 h25)
  exact c4138 h _x11 h26 h27 h7 h6 h3 _x4 _x3 _x2 _x1
theorem c4408 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c584 h _x4 _x3 _x18 t _x10 _x9
  have h1 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 _x10 _x17
  have h2 : ¬ p false 0 6 := fun t => c590 h t _x4 _x9 _x10 _x17 _x18
  have h3 : ¬ p false 2 3 := fun t => c88 h _x4 _x2 t _x17 _x10 _x9
  exact c1564 h _x7 h3 h1 _x14 h2 _x11 _x20 h0
theorem c4409 (_x31 : p true 1 5) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c477 h _x26 t _x34 _x28 _x32 _x42
  have h1 : ¬ p true 0 1 := fun t => c385 h _x26 t _x28 _x34 _x41 _x42
  have h2 : ¬ p true 3 6 := fun t => c757 h _x31 _x28 _x34 _x37 t _x42
  have h3 : ¬ p true 0 2 := fun t => c449 h _x26 t _x34 _x41 _x32 _x31
  have h4 : ¬ p true 2 3 := fun t => c745 h _x31 _x28 t _x37 _x41 _x42
  have h5 : ¬ p true 0 6 := fun t => c491 h t _x26 _x31 _x28 _x34 _x41
  exact c1004 h h1 h3 h0 h5 _x29 h4 _x38 h2
theorem c4410 (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c4376 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4387 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h6 : ¬ p true 3 5 := fun t => c4392 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : ¬ p false 1 2 := fun t => c4403 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c385 h h2 t h8 _x34 h3 h5
  have h10 : ¬ p true 1 3 := fun t => c777 h t h8 h0 h5 h3 _x37
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c4404 h t h7 h5 h4 _x20 _x14 _x34 _x37 h2 _x4 _x3 _x2)
  have h12 : ¬ p false 1 6 := fun t => c4407 h t _x20 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c477 h h2 t _x34 h8 h13 h5
  have h15 : ¬ p true 1 5 := fun t => c4409 h t h13 h10 h8 h6 h5 h3 _x34 _x37 h2
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c4408 h h16 t h12 h11 h7 h4 _x20 _x14 _x4 _x3 _x2
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c775 h h18 h8 h0 h5 t _x37
  have h20 : ¬ p true 0 2 := fun t => c433 h h2 t h8 h18 h3 h5
  have h21 : ¬ p true 2 3 := fun t => c835 h h13 h18 _x37 t h0 h5
  exact c3695 h h14 h20 h9 h18 h19 h21 h6 h10 h3 h0 h8
theorem c4411 (_x18 : ¬ p false 3 6) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t _x21 _x20
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 0 6 := fun t => c733 h t h3 h2 _x34 _x37 h4
  have h6 : ¬ p true 1 6 := fun t => c853 h t h1 h2 _x34 _x37 h4
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 _x7 h7 _x20 t
  have h9 : ¬ p false 2 3 := fun t => c236 h _x4 _x3 t _x7 h7 _x20
  have h10 : ¬ p false 4 5 := fun t => c440 h _x4 _x2 _x7 h7 _x21 t
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c1666 h t h9 h8 _x18 _x5 h0 _x14 h10)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 h11 _x7 t _x20
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c699 h h3 t h4 h14 _x34 h12
  have h16 : ¬ p true 0 4 := fun t => c721 h h3 t _x37 h4 h14 h2
  have h17 : ¬ p true 1 4 := fun t => c833 h h1 t _x34 h14 h4 _x38
  have h18 : ¬ p true 1 3 := fun t => c819 h h1 t h4 h14 _x34 h12
  have h19 : ¬ p true 0 2 := fun t => c659 h h3 t h14 h4 _x37 h12
  have h20 : ¬ p true 1 2 := fun t => c779 h h1 t h14 h4 _x37 h12
  exact c905 h h19 h15 h16 h5 h20 h18 h17 h6
theorem c4412 (_x40 : p true 4 5) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 4 6 := fun t => c3104 h _x33 _x37 _x31 _x38 _x34 _x30 _x40 t _x35 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c3173 h _x38 _x34 _x29 _x30 _x33 _x37 _x31 _x40 t h0 _x35)
  have h2 : ¬ p true 1 6 := fun t => c839 h t _x30 _x37 _x38 _x35 h1
  have h3 : ¬ p true 3 6 := fun t => c833 h _x31 _x30 _x34 h1 t _x38
  exact c3151 h h2 _x37 _x29 _x38 _x31 _x42 _x40 h3 _x34 _x30 _x33 h0 _x35
theorem c4413 (_x7 : p false 1 2) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t h0 h1
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c4411 h t _x7 h0 _x38 h1 _x14 _x34 _x37 h3 _x4 _x3 _x2)
  have h7 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t h6 h1
  have h8 : ¬ p false 2 4 := fun t => c148 h _x3 _x1 _x7 t h1 h6
  have h9 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 _x7 t h1 h6
  have h10 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t h6 h1
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : ¬ p true 4 5 := fun t => c4412 h t h13 h12 h11 h5 _x42 _x38 h2 _x34 _x37
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c440 h _x4 _x2 _x7 t h0 h15
  have h17 : ¬ p false 2 6 := fun t => c392 h _x4 _x1 _x7 t h0 h15
  exact c1162 h h7 h9 h4 h16 h10 h8 _x14 h17
theorem c4414 (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 1 2 := fun t => c4413 h t _x42 h2 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 4 6 := fun t => c4364 h h5 h3 h4 _x17 t _x14 _x34 _x37 h1 _x4 _x3 _x2
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p false 3 4 := fun t => c536 h _x3 _x1 _x10 h4 h8 t
  have h11 : ¬ p false 1 3 := fun t => c556 h _x4 _x3 t _x10 h4 h8
  have h12 : ¬ p false 2 4 := fun t => c416 h _x2 _x1 _x10 h4 h8 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c1412 h h3 h12 _x14 t h11 h10 _x17 _x18)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h15 : ¬ p false 1 4 := fun t => c3319 h _x10 h11 h10 _x17 _x14 h12 t h4 h3 _x4 _x3 _x2
  have h16 : ¬ p false 4 5 := fun t => c3332 h _x10 _x17 h10 h11 h12 _x14 t h8 h3 _x3 _x2 _x1
  have h17 : ¬ p false 2 3 := fun t => c294 h _x3 _x1 _x10 h4 h13 t
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h21 : ¬ p true 1 6 := fun t => c831 h t h18 _x34 h9 h2 h5
  have h22 : ¬ p true 2 6 := fun t => c781 h h18 h7 t h5 h2 h19
  exact c3650 h _x37 h18 _x2 h20 _x34 h6 h2 h21 h14 _x42 h22 h9 h7 _x4
theorem c4415 (_x8 : p false 1 3) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c224 h _x3 _x2 t _x20 _x9 _x8
  have h1 : ¬ p false 2 4 := fun t => c216 h _x3 _x2 t _x20 _x11 _x8
  have h2 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 _x11 _x20
  have h3 : ¬ p false 4 5 := fun t => c560 h _x4 _x3 _x8 _x11 _x21 t
  exact c1516 h _x7 h2 h1 h0 _x5 _x10 _x17 h3
theorem c4416 (_x9 : p false 1 4) (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 1 5 := fun t => c4414 h t _x18 _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c853 h t h3 h1 _x34 _x37 h0
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 1 2 := fun t => c4413 h t _x42 h7 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c125 h h6 t _x37 _x34 h9 h3
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : ¬ p true 4 6 := fun t => c4364 h h0 h8 h11 _x17 t _x14 _x34 _x37 h6 _x4 _x3 _x2
  have h13 : ¬ p true 0 1 := fun t => c27 h h6 t h9 _x34 _x37 h7
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h15 : ¬ p false 1 3 := fun t => c4415 h t _x9 _x11 h2 h8 h11 _x17 h14 h5 _x4 _x3 _x2
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c3654 h h10 h13 h9 h3 _x37 _x34 h12 h4 h16 _x42 t h1)
  have h18 : ¬ p true 4 5 := fun t => c819 h h3 h16 h0 h17 _x34 t
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 2 6 := fun t => c400 h _x2 _x1 _x9 h19 h11 t
  have h21 : ¬ p false 2 4 := fun t => c428 h _x2 _x1 _x11 h11 h19 t
  have h22 : ¬ p false 3 4 := fun t => c548 h _x3 _x1 _x11 h11 h19 t
  exact c1412 h h8 h21 _x14 h20 h15 h22 _x17 _x18
theorem c4417 (_x11 : p false 1 6) (_x18 : ¬ p false 3 6) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 1 5 := fun t => c4414 h t _x18 _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c853 h t h3 h1 _x34 _x37 h0
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 1 2 := fun t => c4413 h t _x42 h7 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : ¬ p true 4 6 := fun t => c4364 h h0 h8 h9 _x17 t _x14 _x34 _x37 h6 _x4 _x3 _x2
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h12 : ¬ p true 0 1 := fun t => c27 h h6 t h11 _x34 _x37 h7
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h14 : ¬ p false 1 4 := fun t => c4416 h t _x11 _x18 _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c75 h h6 t h11 h15 _x37 h7
  have h17 : ¬ p true 2 6 := fun t => c841 h h3 h15 _x37 h0 t h1
  have h18 : ¬ p true 2 3 := fun t => c3615 h h16 h12 h15 h10 _x37 _x34 h4 h3 t _x42 h17 h1 h11
  have h19 : ¬ p true 1 3 := fun t => c3656 h h15 h3 h11 _x37 _x34 h10 h7 h4 t _x42 h17 h1
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h19)
  exact c204 h _x4 _x2 h20 h21 _x11 h13
theorem c4418 (_x18 : ¬ p false 3 6) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : ¬ p false 1 5 := fun t => c4414 h t _x18 _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c853 h t h3 h0 _x34 _x37 h1
  have h5 : ¬ p false 1 6 := fun t => c4417 h t _x18 _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  exact c11 h h5 h4
theorem c4419 (_x41 : p true 4 6) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x7 : ¬ p false 1 2) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 0 4 := fun t => c139 h _x26 t _x37 _x29 h1 h0
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 0 1 := fun t => c27 h _x26 t h1 _x34 _x37 h3
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 1 6 := fun t => c811 h t _x29 h3 h0 _x34 _x41
  have h7 : ¬ p true 2 6 := fun t => c813 h _x30 _x29 h3 h0 t _x41
  have h8 : ¬ p true 3 6 := fun t => c4364 h t _x7 h5 _x17 _x41 _x14 _x34 _x37 _x26 _x4 _x3 _x2
  exact c1160 h h4 _x23 _x24 h2 h6 h7 h8 _x42
theorem c4420 (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c759 h t _x28 _x34 _x40 _x38 _x39
  have h1 : ¬ p true 2 6 := fun t => c821 h _x30 _x29 _x39 t _x35 _x40
  exact c3648 h _x23 _x22 _x30 _x33 _x34 _x41 _x38 h0 _x29 _x42 h1 _x35 _x28
theorem c4421 (_x10 : p false 1 5) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c4418 h t _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p false 1 2 := fun t => c4413 h t _x42 h1 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c27 h h3 t h5 _x34 _x37 h1
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p false 4 5 := fun t => c532 h _x3 _x1 _x10 t h8 h0
  have h11 : ¬ p false 1 3 := fun t => c556 h _x4 _x3 t _x10 h7 h8
  have h12 : ¬ p false 1 4 := fun t => c584 h _x4 _x3 h0 h7 _x10 t
  have h13 : ¬ p false 2 3 := fun t => c296 h _x2 _x1 _x10 h7 h0 t
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h18 : ¬ p true 0 3 := fun t => c107 h h3 t h15 h5 _x34 h14
  have h19 : ¬ p true 0 2 := fun t => c71 h h3 t h5 h15 _x37 h14
  have h20 : ¬ p true 0 4 := fun t => c139 h h3 t _x37 h15 h5 h9
  have h21 : ¬ p true 4 6 := fun t => c4419 h t h19 h18 h16 h15 h4 _x42 _x17 _x14 _x34 _x37 h3 _x4 _x3 _x2
  have h22 : ¬ p true 3 6 := fun t => c4420 h t h21 h19 h17 h16 h15 h14 h6 h5 _x42 h1 h9 _x34
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c1157 h h6 h19 h18 h20 t h22 h21 _x42)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c1158 h h6 h19 h18 h20 t h22 h21 _x42)
  exact c839 h h24 h16 _x37 h1 h9 h23
theorem c4422 (_x41 : p true 4 6) (_x9 : p false 1 4) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 3 6 := fun t => c763 h _x31 h0 _x34 _x41 t h1
  exact c4365 h _x9 h2 _x7 _x42 _x17 _x41 _x35 _x34 _x37 _x4 _x3 _x2 _x1
theorem c4423 (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c759 h t _x28 _x34 _x40 _x38 _x39
  have h1 : ¬ p true 2 6 := fun t => c779 h _x31 _x28 t _x39 _x37 _x40
  exact c1159 h _x22 _x23 _x24 _x25 h0 h1 _x41 _x42
theorem c4424 (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x37 : p true 3 4) (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4423 h t _x41 _x23 _x25 _x40 _x24 _x31 _x22 _x28 _x42 _x38 _x34 _x37
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c1157 h _x22 _x23 _x24 _x25 t h0 _x41 _x42)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c1158 h _x22 _x23 _x24 _x25 t h0 _x41 _x42)
  exact c857 h h2 _x31 _x38 _x37 _x34 h1
theorem c4425 (_x9 : p false 1 4) (_x11 : p false 1 6) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 1 2 := fun t => c4413 h t _x42 h2 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c4421 h t _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c125 h h1 t _x37 _x34 h4 h6
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c4418 h t _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h9 : ¬ p true 0 1 := fun t => c27 h h1 t h4 _x34 _x37 h2
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 _x9 h11 h8 t
  have h14 : ¬ p false 4 5 := fun t => c520 h _x3 _x1 _x9 t h10 h8
  have h15 : ¬ p false 1 3 := fun t => c4415 h t _x9 _x11 h5 h3 h10 _x17 h11 h0 _x4 _x3 _x2
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h19 : ¬ p true 0 4 := fun t => c141 h h1 t _x37 h16 h4 h6
  have h20 : ¬ p true 0 2 := fun t => c71 h h1 t h4 h18 _x37 h17
  have h21 : ¬ p true 4 6 := fun t => c4422 h t _x9 h6 h3 _x42 _x17 h12 _x34 _x37 _x4 _x3 _x2 _x1
  exact c4424 h h21 h20 _x37 h19 h17 h7 h6 h9 h4 _x42 h2 _x34
theorem c4426 (_x41 : p true 4 6) (_x30 : p true 1 4) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c75 h _x26 t h0 _x30 _x37 h1
  have h3 : ¬ p true 0 3 := fun t => c125 h _x26 t _x37 _x34 h0 _x31
  have h4 : ¬ p true 0 1 := fun t => c27 h _x26 t h0 _x34 _x37 h1
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 3 6 := fun t => c763 h _x31 h0 _x34 _x41 t h1
  have h7 : ¬ p true 1 6 := fun t => c767 h t h0 h5 h1 _x37 _x41
  have h8 : ¬ p true 2 6 := fun t => c783 h _x31 h0 t _x41 _x37 h1
  have h9 : ¬ p true 1 3 := fun t => c4419 h _x41 h2 h3 _x30 t _x7 _x42 _x17 _x14 _x34 _x37 _x26 _x4 _x3 _x2
  have h10 : ¬ p true 2 3 := fun t => c3611 h h2 h4 _x30 h6 _x37 _x34 h7 _x31 t _x42 h8 h5 h0
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  exact c204 h _x4 _x2 h12 h11 _x11 _x20
theorem c4427 (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x22 : ¬ p true 0 1) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c831 h t _x30 _x34 _x35 _x38 _x39
  have h1 : ¬ p true 2 6 := fun t => c841 h _x31 _x30 _x37 _x39 t _x35
  have h2 : ¬ p true 2 3 := fun t => c3615 h _x23 _x22 _x30 _x41 _x37 _x34 h0 _x31 t _x42 h1 _x35 _x28
  have h3 : ¬ p true 1 3 := fun t => c3656 h _x30 _x31 _x28 _x37 _x34 _x41 _x38 h0 t _x42 h1 _x35
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  exact c204 h _x4 _x2 h4 h5 _x11 _x20
theorem c4428 (_x8 : p false 1 3) (_x41 : ¬ p true 4 6) (_x23 : ¬ p true 0 2) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c125 h _x26 t _x37 _x34 _x28 _x31
  have h1 : ¬ p true 0 1 := fun t => c27 h _x26 t _x28 _x34 _x37 _x38
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 _x11 _x20
  have h4 : ¬ p false 4 5 := fun t => c560 h _x4 _x3 _x8 _x11 h2 t
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h7 : ¬ p true 0 4 := fun t => c141 h _x26 t _x37 h5 _x28 _x31
  exact c4424 h _x41 _x23 _x37 h7 h6 h0 _x31 h1 _x28 _x42 _x38 _x34
theorem c4429 (_x11 : p false 1 6) (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 1 2 := fun t => c4413 h t _x42 h2 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c4421 h t _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c125 h h1 t _x37 _x34 h4 h6
  have h8 : ¬ p true 0 1 := fun t => c27 h h1 t h4 _x34 _x37 h2
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 1 4 := fun t => c4425 h t _x11 _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c75 h h1 t h4 h12 _x37 h2
  have h14 : ¬ p true 4 6 := fun t => c4426 h t h12 _x11 h6 h3 _x42 _x17 h9 _x14 _x34 _x37 h1 _x4 _x3 _x2
  have h15 : ¬ p true 3 6 := fun t => c4427 h t h14 h13 h12 _x11 h6 h8 h4 _x42 h2 h9 h10 _x34 _x37 _x4 _x2
  have h16 : ¬ p false 1 3 := fun t => c4428 h t h14 h13 _x11 h6 h4 _x42 h2 h9 _x34 _x37 h1 _x4 _x3 _x2
  have h17 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c139 h h1 t _x37 h17 h4 h10
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c3668 h h18 h13 h8 h15 h12 _x34 h14 h17 _x42 t h10)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c1158 h h8 h13 h7 h18 t h15 h14 _x42)
  exact c839 h h20 h12 _x37 h2 h10 h19
theorem c4430 (_x9 : p false 1 4) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x18 : p false 3 6) (_x22 : ¬ p true 0 1) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 _x9 h2 _x18 t
  have h5 : ¬ p false 4 5 := fun t => c520 h _x3 _x1 _x9 t h1 _x18
  have h6 : ¬ p false 1 3 := fun t => c222 h _x4 _x2 h0 _x18 t _x9
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  exact c3674 h _x22 _x37 _x39 h8 h7 _x31 _x34 _x41 h9 _x42 _x36 h3 _x28
theorem c4431 (_x42 : ¬ p true 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 1 2 := fun t => c4413 h t _x42 h0 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c27 h h4 t h6 _x34 _x37 h0
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c4418 h t _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h9 : ¬ p false 1 5 := fun t => c4421 h t _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p false 1 6 := fun t => c4429 h t _x42 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c767 h h12 h6 h2 h0 _x37 t
  have h14 : ¬ p true 2 6 := fun t => c857 h h12 h10 h0 _x37 _x34 t
  have h15 : ¬ p true 3 6 := fun t => c853 h h12 h10 h2 _x34 _x37 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : ¬ p false 1 4 := fun t => c4430 h t h15 h14 h13 h10 h8 h7 h6 _x42 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c75 h h4 t h6 h18 _x37 h0
  have h20 : ¬ p true 2 3 := fun t => c3621 h h7 h15 _x34 h18 _x37 h13 h10 t h0 _x42 h14 h2 h6
  have h21 : ¬ p true 1 3 := fun t => c3678 h h19 h7 h15 h18 h10 _x34 h0 h13 t _x42 h14 h2 h6
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h21)
  exact c156 h _x4 _x1 h23 h22 h16 h1
theorem c4432 (_x9 : p false 1 4) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c436 h _x4 _x2 _x7 _x10 t _x20
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 3 6 := fun t => c196 h _x3 _x2 _x7 _x9 _x20 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 0 6 := fun t => c733 h t h2 h1 _x34 _x37 h4
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c434 h h6 _x2 _x7 _x10 t _x20
  have h8 : ¬ p false 2 3 := fun t => c234 h h6 _x3 t _x7 _x9 _x20
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : ¬ p true 2 6 := fun t => c2973 h _x34 _x42 h10 h1 t h9 h4 _x38 _x37
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c228 h _x4 _x3 t _x7 h12 _x20
  have h14 : ¬ p false 3 4 := fun t => c242 h h6 _x3 t _x9 _x7 h12
  exact c1663 h h13 h8 h14 h3 _x5 _x14 h7 h0
theorem c4433 (_x41 : p true 4 6) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4431 h t _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 4 := fun t => c4432 h t _x10 _x7 h3 h2 h1 _x14 _x34 _x37 h0 _x4 _x3 _x2
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p false 5 6 := fun t => c436 h _x4 _x2 _x7 _x10 t h1
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 3 6 := fun t => c4371 h t h4 h6 _x7 h3 _x17 _x41 h7 _x34 _x37 h0 _x4 _x3
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t h9 h1
  have h11 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t h9 h1
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  exact c797 h h5 h12 h13 h7 h3 _x41
theorem c4434 (_x39 : p true 3 6) (_x30 : p true 1 4) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c733 h t _x26 _x35 _x34 _x37 _x39
  have h1 : ¬ p true 1 3 := fun t => c825 h _x30 t _x39 _x42 _x35 _x34
  have h2 : ¬ p true 1 6 := fun t => c831 h t _x30 _x34 _x35 _x38 _x39
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h6 : ¬ p false 4 5 := fun t => c434 h h3 _x2 _x7 _x10 t _x20
  have h7 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 h4 _x7 t _x20
  have h8 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t h4 h5 _x20
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  exact c2972 h h1 _x34 _x42 h10 h9 _x39 _x38 _x37 _x35 h11
theorem c4435 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4431 h t _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c4432 h t _x10 _x7 h0 h1 h2 _x14 _x34 _x37 h4 _x4 _x3 _x2
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c4433 h t _x10 _x7 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h9 : ¬ p true 3 6 := fun t => c4434 h t h7 _x10 _x7 h0 h1 h2 h3 _x34 _x37 h5 _x4 _x3 _x2
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t h10 h2
  have h12 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t h10 h2
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : ¬ p true 1 6 := fun t => c803 h t h13 _x37 _x34 h3 h0
  have h16 : ¬ p true 0 1 := fun t => c39 h h5 t h13 _x37 _x34 h3
  have h17 : ¬ p true 2 6 := fun t => c817 h h7 h13 h1 h0 t _x34
  have h18 : ¬ p true 0 3 := fun t => c111 h h5 t h13 h7 _x34 h3
  have h19 : ¬ p true 0 2 := fun t => c91 h h5 t _x34 h7 h13 h1
  have h20 : ¬ p true 0 4 := fun t => c133 h h5 t h7 h13 h14 h3
  exact c1161 h h16 h19 h18 h20 h15 h17 h9 h8
theorem c4436 (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 3 6 := fun t => c196 h _x3 _x2 _x7 _x9 _x20 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c4411 h h3 _x7 t _x38 _x20 _x14 _x34 _x37 _x5 _x4 _x3 _x2
  have h6 : ¬ p true 0 6 := fun t => c733 h t h2 h1 _x34 _x37 h4
  have h7 : ¬ p true 0 2 := fun t => c637 h h2 t _x34 _x37 h4 _x42
  have h8 : ¬ p true 1 2 := fun t => c757 h h0 t _x34 _x37 h4 _x42
  have h9 : ¬ p true 1 6 := fun t => c853 h t h0 h1 _x34 _x37 h4
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 2 3 := fun t => c234 h h10 _x3 t _x7 _x9 _x20
  have h13 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 _x7 h11 _x20 t
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c1665 h t h12 h13 h3 _x5 _x10 _x14 h5)
  have h16 : ¬ p true 0 4 := fun t => c709 h h2 t _x34 h14 h4 _x42
  have h17 : ¬ p true 1 4 := fun t => c829 h h0 t _x34 h14 h4 _x42
  have h18 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 h15 _x7 t _x20
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c685 h h2 t _x37 _x34 h19 _x42
  have h21 : ¬ p true 1 3 := fun t => c805 h h0 t _x37 _x34 h19 _x42
  exact c905 h h7 h20 h16 h6 h8 h21 h17 h9
theorem c4437 (_x39 : p true 3 6) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c853 h t _x31 _x35 _x34 _x37 _x39
  have h1 : ¬ p true 2 3 := fun t => c829 h _x31 _x30 _x34 t _x39 _x42
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  exact c236 h _x4 _x3 h3 _x7 h2 _x20
theorem c4438 (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4431 h t _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 1 5 := fun t => c4435 h t _x7 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c4436 h t h6 _x7 h0 h1 h2 _x14 _x34 _x37 h4 _x4 _x3 _x2
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c4437 h t h9 h7 _x7 h0 h2 h3 _x34 _x37 _x4 _x3
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t h11 h2
  have h13 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t h11 h2
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c8 h h12 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c803 h t h14 _x37 _x34 h3 h0
  have h17 : ¬ p true 0 1 := fun t => c39 h h5 t h14 _x37 _x34 h3
  have h18 : ¬ p true 2 6 := fun t => c817 h h9 h14 h1 h0 t _x34
  have h19 : ¬ p true 0 3 := fun t => c111 h h5 t h14 h9 _x34 h3
  have h20 : ¬ p true 0 2 := fun t => c91 h h5 t _x34 h9 h14 h1
  have h21 : ¬ p true 4 6 := fun t => c793 h h7 h14 h15 _x34 t h0
  exact c3739 h h20 h17 h19 h10 h15 h7 h9 h16 h14 h21 h18 h3
theorem c4439 (_x8 : p false 1 3) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c224 h _x3 _x2 t _x20 _x9 _x8
  have h1 : ¬ p false 2 4 := fun t => c216 h _x3 _x2 t _x20 _x11 _x8
  have h2 : ¬ p false 5 6 := fun t => c556 h _x4 _x3 _x8 _x10 t _x20
  have h3 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 _x11 _x20
  have h4 : ¬ p false 4 5 := fun t => c554 h _x6 _x3 _x8 _x10 t _x20
  exact c1513 h _x7 h3 h1 h0 _x5 _x17 h4 h2
theorem c4440 (_x39 : p true 3 6) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4431 h t _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 1 2 := fun t => c4438 h t _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c755 h t h3 _x34 _x37 h1 h0
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 0 6 := fun t => c733 h t h9 h7 _x34 _x37 _x39
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c4439 h t h11 _x9 _x10 h5 h2 _x17 h6 h8 _x4 _x3 _x2
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c761 h h13 h3 _x34 t h0 _x39
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c446 h h11 _x2 t h15 _x10 h5
  have h17 : ¬ p false 3 4 := fun t => c566 h h11 _x3 t h15 _x10 h5
  exact c3332 h _x10 _x17 h17 h12 h16 _x14 h15 h6 h2 _x3 _x2 _x1
theorem c4441 (_x9 : p false 1 4) (_x10 : p false 1 5) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4431 h t _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 1 2 := fun t => c4438 h t _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c755 h t h3 _x34 _x37 h1 h0
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c27 h h7 t h3 _x34 _x37 h1
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p true 3 6 := fun t => c4440 h t _x9 _x10 _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c532 h _x3 _x1 _x10 t h9 h12
  have h14 : ¬ p false 5 6 := fun t => c584 h _x4 _x3 h12 t _x10 _x9
  have h15 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t _x9 h5 h12
  have h16 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 _x9 h9 h12 t
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c1513 h h2 h16 h15 t h6 _x17 h13 h14)
  have h19 : ¬ p false 1 3 := fun t => c222 h _x4 _x2 h18 h12 t _x9
  have h20 : p true 1 3 := Classical.byContradiction (fun t => c8 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c765 h h20 h3 _x34 t h0 h1
  have h22 : ¬ p true 0 4 := fun t => c139 h h7 t _x37 h20 h3 h10
  have h23 : ¬ p true 0 3 := fun t => c107 h h7 t h20 h3 _x34 h17
  have h24 : ¬ p true 0 2 := fun t => c71 h h7 t h3 h20 _x37 h17
  have h25 : ¬ p true 2 6 := fun t => c789 h h20 h3 t h0 h17 _x37
  exact c1161 h h8 h24 h23 h22 h4 h25 h11 h21
theorem c4442 (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c131 h _x26 t _x30 _x28 _x33 _x38
  have h1 : ¬ p true 4 6 := fun t => c749 h _x30 _x28 _x33 _x38 _x42 t
  exact c1161 h _x22 _x23 _x24 h0 _x32 _x36 _x39 h1
theorem c4443 (_x30 : p true 1 4) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c755 h t _x28 _x34 _x37 _x38 _x42
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 0 1 := fun t => c27 h _x26 t _x28 _x34 _x37 _x38
  have h3 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h4 : ¬ p true 2 6 := fun t => c787 h _x30 _x28 t _x42 _x38 _x37
  have h5 : ¬ p true 0 3 := fun t => c123 h _x26 t _x37 _x30 _x28 _x35
  have h6 : ¬ p true 0 2 := fun t => c75 h _x26 t _x28 _x30 _x37 _x38
  have h7 : ¬ p true 2 3 := fun t => c4442 h t h6 h5 h4 h3 _x30 h2 h0 _x28 _x42 _x38 _x26
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c204 h _x4 _x2 h8 t h1 _x20
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c765 h h10 _x28 _x34 t _x42 _x38
  have h12 : ¬ p true 0 4 := fun t => c139 h _x26 t _x37 h10 _x28 _x35
  exact c1161 h h2 h6 h5 h12 h0 h4 h3 h11
theorem c4444 (_x8 : p false 1 3) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x10 : ¬ p false 1 5) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c224 h _x3 _x2 t _x20 _x9 _x8
  have h1 : ¬ p false 5 6 := fun t => c4415 h _x8 _x9 _x11 _x10 _x7 t _x17 _x20 _x5 _x4 _x3 _x2
  exact c1515 h _x7 _x12 _x13 h0 _x5 _x10 _x17 h1
theorem c4445 (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4431 h t _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 2 := fun t => c4438 h t _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c755 h t h7 _x34 _x37 h4 h5
  have h9 : ¬ p true 0 1 := fun t => c27 h h3 t h7 _x34 _x37 h4
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : ¬ p true 1 4 := fun t => c4443 h t h7 h5 h4 h0 h1 _x34 _x37 h3 _x4 _x2
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c4441 h h12 t _x17 _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c757 h h14 h7 _x34 _x37 t h5
  have h16 : ¬ p true 0 3 := fun t => c125 h h3 t _x37 _x34 h7 h14
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h18 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t h12 h10 h17
  have h19 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 h12 h0 h17 t
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c745 h h14 h7 h20 _x37 t h5
  have h22 : ¬ p true 0 4 := fun t => c141 h h3 t _x37 h20 h7 h14
  have h23 : ¬ p false 1 3 := fun t => c4444 h t h19 h18 h13 h12 h10 h6 _x17 h0 h2 _x4 _x3 _x2
  have h24 : p true 1 3 := Classical.byContradiction (fun t => c8 h h23 t)
  have h25 : ¬ p true 2 6 := fun t => c805 h h14 h24 _x37 _x34 t h5
  have h26 : ¬ p true 0 2 := fun t => c95 h h3 t _x34 _x37 h24 h14
  exact c1161 h h9 h26 h16 h22 h8 h25 h15 h21
theorem c4446 (_x10 : p false 1 5) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p false 1 4 := fun t => c524 h _x3 _x1 t _x20 h0 _x17
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p true 0 3 := fun t => c123 h _x26 t _x37 h2 _x28 _x35
  have h4 : ¬ p false 1 3 := fun t => c508 h _x4 _x1 t _x17 h0 _x20
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c139 h _x26 t _x37 h5 _x28 _x35
  have h7 : ¬ p true 0 1 := fun t => c39 h _x26 t h5 _x37 _x34 _x35
  have h8 : ¬ p false 1 6 := fun t => c572 h _x4 _x3 _x17 _x10 t _x20
  have h9 : ¬ p false 3 6 := fun t => c528 h _x4 _x1 _x10 _x17 t _x20
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : ¬ p true 4 5 := fun t => c771 h h10 _x28 _x35 t _x37 h11
  have h13 : ¬ p true 0 6 := fun t => c497 h t _x26 _x35 _x34 h2 h10
  have h14 : ¬ p true 1 5 := fun t => c853 h h10 t _x35 _x34 _x37 h11
  have h15 : ¬ p true 3 5 := fun t => c831 h h10 h2 _x34 _x35 t h11
  exact c1093 h h7 h3 h6 h13 h14 h15 h12 _x42
theorem c4447 (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 6 := fun t => c853 h t _x31 _x35 _x34 _x37 _x39
  have h1 : ¬ p true 2 6 := fun t => c841 h _x31 _x30 _x37 _x39 t _x35
  have h2 : ¬ p true 4 6 := fun t => c823 h _x31 _x29 _x39 t _x34 _x35
  exact c1159 h _x22 _x23 _x24 _x25 h0 h1 h2 _x42
theorem c4448 (_x19 : p false 4 5) (_x10 : ¬ p false 1 5) (_x12 : ¬ p false 2 3) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 6 := fun t => c664 h _x3 _x2 t _x20 _x19 _x17
  have h1 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t _x20 _x19 _x17
  exact c1162 h _x8 _x9 _x10 h1 _x12 _x13 _x14 h0
theorem c4449 (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x7 : ¬ p false 1 2) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4412 h _x40 _x33 _x30 _x29 _x31 _x42 t _x35 _x34 _x37
  have h1 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c39 h h2 t _x29 _x37 _x34 _x35
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 4 := fun t => c139 h h2 t _x37 _x29 h4 _x35
  have h6 : ¬ p true 0 3 := fun t => c123 h h2 t _x37 _x30 h4 _x35
  have h7 : ¬ p true 0 2 := fun t => c95 h h2 t _x34 _x37 _x29 _x31
  have h8 : ¬ p true 3 6 := fun t => c4447 h t h7 _x31 h6 h5 h3 _x30 _x29 _x42 _x35 _x34 _x37
  have h9 : ¬ p true 2 6 := fun t => c3348 h _x42 h0 _x29 _x32 _x34 t _x35 _x7 _x4 _x3 _x2 _x1
  exact c3638 h h3 _x33 h8 _x40 _x30 _x31 _x37 _x32 _x29 _x42 h9 _x35 h4
theorem c4450 (_x42 : ¬ p true 5 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c4445 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 1 3 := fun t => c508 h _x4 _x1 t h0 h5 h1
  have h7 : ¬ p false 1 2 := fun t => c4070 h t h0 _x14 h1 h5 _x4 _x3 _x2 _x1
  have h8 : ¬ p false 1 4 := fun t => c524 h _x3 _x1 t h1 h5 h0
  have h9 : ¬ p false 2 4 := fun t => c644 h _x3 _x2 t h1 h5 h0
  have h10 : ¬ p false 2 3 := fun t => c628 h _x4 _x2 t h0 h5 h1
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h15 : ¬ p true 0 1 := fun t => c39 h h4 t h11 _x37 _x34 h2
  have h16 : ¬ p true 0 4 := fun t => c139 h h4 t _x37 h11 h12 h2
  have h17 : ¬ p true 0 3 := fun t => c123 h h4 t _x37 h13 h12 h2
  have h18 : ¬ p false 1 5 := fun t => c4446 h t h12 _x42 h0 h1 h2 _x34 _x37 h4 _x4 _x3 _x1
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 0 2 := fun t => c95 h h4 t _x34 _x37 h11 h19
  have h21 : ¬ p true 3 6 := fun t => c4447 h t h20 h19 h17 h16 h15 h13 h11 _x42 h2 _x34 _x37
  have h22 : ¬ p false 4 5 := fun t => c4448 h t h18 h10 h9 h8 h6 h0 h1 _x14 _x3 _x2 _x1
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c4449 h t h23 h19 h14 h13 h11 h7 _x42 h2 _x34 _x37 _x4 _x3 _x2 _x1)
  have h25 : ¬ p true 4 6 := fun t => c851 h h24 h19 h2 h14 _x37 t
  have h26 : ¬ p true 2 6 := fun t => c807 h h24 h11 _x37 h23 h2 t
  exact c3682 h h20 h21 h23 h15 h14 h13 h19 h25 h11 _x42 h26 h2 h12
theorem c4451 (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4450 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c4445 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 1 6 := fun t => c572 h _x4 _x3 h1 _x10 t h2
  have h7 : ¬ p false 3 6 := fun t => c528 h _x4 _x1 _x10 h1 t h2
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : ¬ p true 1 3 := fun t => c803 h h8 t _x37 _x34 h3 h0
  have h11 : ¬ p true 0 6 := fun t => c733 h t h5 h3 _x34 _x37 h9
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h14 : ¬ p false 4 5 := fun t => c554 h h13 _x3 h12 _x10 t h2
  have h15 : ¬ p false 3 4 := fun t => c526 h h13 _x1 _x10 h1 t h2
  have h16 : ¬ p false 1 4 := fun t => c570 h h13 _x3 h1 _x10 t h2
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p true 1 2 := fun t => c771 h h8 t h3 h17 _x37 h9
  have h20 : ¬ p true 2 3 := fun t => c835 h h8 h18 _x37 t h3 h0
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : ¬ p false 2 4 := fun t => c126 h _x4 _x3 h1 _x10 h21 t
  have h24 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 h12 h21 t h2
  exact c2077 h _x2 h24 h6 h16 h23 h22 h7 h13 _x10 h15 h12 _x4
theorem c4452 (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x10 : ¬ p false 1 5) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 4 5 := fun t => c76 h _x3 _x2 _x7 _x9 t _x17
  have h4 : ¬ p false 3 6 := fun t => c196 h _x3 _x2 _x7 _x9 _x20 t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : ¬ p true 0 6 := fun t => c733 h t h2 h1 _x34 _x37 h6
  have h8 : ¬ p true 1 6 := fun t => c853 h t h0 h1 _x34 _x37 h6
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : ¬ p false 2 3 := fun t => c234 h h9 _x3 t _x7 _x9 _x20
  have h12 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 _x7 h10 _x20 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c1665 h t h11 h12 h4 _x5 _x10 _x14 _x21)
  have h14 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 h13 _x7 t _x20
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c685 h h2 t _x37 _x34 h15 _x42
  have h17 : ¬ p true 1 3 := fun t => c819 h h0 t h6 h15 _x34 h5
  exact c4394 h h15 h17 h0 h5 h16 h6 _x42 h1 _x34 _x37 h2
theorem c4453 (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c4451 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4450 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c4445 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c4070 h _x7 h3 _x14 h4 t _x4 _x3 _x2 _x1
  have h9 : ¬ p false 1 4 := fun t => c4452 h t h8 _x7 h0 h2 h3 h4 _x14 _x34 _x37 h6 _x4 _x3 _x2
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c4437 h t h10 h1 _x7 h2 h4 h5 _x34 _x37 _x4 _x3
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t h12 h4
  have h14 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t h12 h4
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h13 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : ¬ p true 1 6 := fun t => c803 h t h15 _x37 _x34 h5 h2
  have h18 : ¬ p true 0 1 := fun t => c39 h h7 t h15 _x37 _x34 h5
  have h19 : ¬ p true 0 4 := fun t => c133 h h7 t h10 h15 h16 h5
  have h20 : ¬ p true 4 6 := fun t => c797 h h10 h15 h16 h5 h2 t
  have h21 : ¬ p true 2 6 := fun t => c805 h h1 h15 _x37 _x34 t h2
  have h22 : ¬ p true 0 2 := fun t => c95 h h7 t _x34 _x37 h15 h1
  have h23 : ¬ p true 0 3 := fun t => c111 h h7 t h15 h10 _x34 h5
  exact c1161 h h18 h22 h23 h19 h17 h21 h11 h20
theorem c4454 (_x8 : p false 1 3) (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p true 3 6 := fun t => c757 h h1 h0 _x34 _x37 t _x42
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 _x9 _x20 h3 t
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c745 h h1 h0 h5 _x37 t _x42
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p true 0 4 := fun t => c141 h h7 t _x37 h5 h0 h1
  have h9 : ¬ p false 5 6 := fun t => c524 h _x3 _x1 _x9 _x20 t _x17
  have h10 : ¬ p true 0 3 := fun t => c125 h h7 t _x37 _x34 h0 h1
  have h11 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 _x8 h3 _x20 t
  have h12 : ¬ p false 2 6 := fun t => c224 h _x3 _x2 t _x20 _x9 _x8
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c1514 h _x7 h4 h11 h12 _x5 _x10 t h9)
  have h15 : ¬ p true 1 3 := fun t => c805 h h1 t _x37 _x34 h13 _x42
  have h16 : ¬ p true 1 4 := fun t => c837 h h1 t _x37 h5 h13 _x42
  have h17 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t _x20 h14 _x17
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c755 h h18 h0 _x34 _x37 t _x42
  have h20 : ¬ p true 4 5 := fun t => c861 h h18 h1 t _x37 h5 h13
  exact c1649 h h10 h15 h19 h2 h8 h16 h20 h6
theorem c4455 (_x9 : p false 1 4) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 3 6 := fun t => c757 h h0 h1 _x34 _x37 t _x42
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 0 3 := fun t => c125 h h4 t _x37 _x34 h1 h0
  have h6 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 _x9 _x20 h3 t
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c141 h h4 t _x37 h7 h1 h0
  have h9 : ¬ p true 4 6 := fun t => c745 h h0 h1 h7 _x37 t _x42
  have h10 : ¬ p false 1 3 := fun t => c4454 h t _x9 _x7 _x10 _x42 _x17 _x20 _x34 _x37 _x5 _x3 _x2 _x1
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c803 h t h11 _x37 _x34 _x35 _x42
  have h13 : ¬ p true 0 1 := fun t => c39 h h4 t h11 _x37 _x34 _x35
  have h14 : ¬ p true 2 6 := fun t => c805 h h0 h11 _x37 _x34 t _x42
  have h15 : ¬ p true 0 2 := fun t => c95 h h4 t _x34 _x37 h11 h0
  exact c1161 h h13 h15 h5 h8 h12 h14 h2 h9
theorem c4456 (_x32 : ¬ p true 1 6) (_x8 : p false 1 3) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 4 5 := fun t => c544 h _x3 _x1 h2 _x20 t _x17
  have h4 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 h2 _x20
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h7 : ¬ p true 0 1 := fun t => c23 h h1 t _x28 h6 _x37 h5
  have h8 : ¬ p true 0 4 := fun t => c141 h h1 t _x37 h6 _x28 _x31
  have h9 : ¬ p true 4 6 := fun t => c745 h _x31 _x28 h6 _x37 t _x42
  have h10 : ¬ p true 2 6 := fun t => c837 h _x31 _x30 _x37 h6 t _x42
  have h11 : ¬ p true 0 2 := fun t => c87 h h1 t h6 _x37 _x30 _x31
  exact c1161 h h7 h11 _x24 h8 _x32 h10 _x39 h9
theorem c4457 (_x8 : p false 1 3) (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c4410 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 2 := fun t => c4453 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c4450 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c4445 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 1 5 := fun t => c4451 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h9 : ¬ p false 1 4 := fun t => c4455 h t h4 h8 h6 h7 h3 h2 _x34 _x37 h0 _x3 _x2 _x1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c4443 h h10 h5 h6 t h3 h2 _x34 _x37 h1 _x4 _x2
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h13 : ¬ p true 0 3 := fun t => c125 h h1 t _x37 _x34 h5 h12
  have h14 : ¬ p true 3 6 := fun t => c757 h h12 h5 _x34 _x37 t h6
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c4456 h t _x8 h10 h13 h14 h5 h12 h6 h7 h3 _x37 _x4 _x3 _x2 _x1)
  have h16 : ¬ p true 1 3 := fun t => c803 h h15 t _x37 _x34 h2 h6
  have h17 : ¬ p true 2 3 := fun t => c835 h h15 h10 _x37 t h2 h6
  have h18 : ¬ p true 0 2 := fun t => c445 h h1 t _x34 h10 h15 h6
  have h19 : ¬ p true 0 6 := fun t => c497 h t h1 h2 _x34 h10 h15
  have h20 : ¬ p true 0 4 := fun t => c477 h h1 t _x34 h5 h15 h6
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1004 h t h18 h20 h19 h16 h17 h11 h14)
  have h23 : ¬ p false 2 6 := fun t => c156 h _x4 _x1 _x8 h21 t h3
  have h24 : ¬ p true 2 6 := fun t => c397 h h1 h22 h10 _x34 t h6
  exact c15 h h23 h24
theorem c4458 (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4450 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 5 := fun t => c4451 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p false 1 2 := fun t => c4453 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c757 h h5 h7 _x34 _x37 t h3
  have h9 : ¬ p true 0 3 := fun t => c125 h h1 t _x37 _x34 h7 h5
  have h10 : ¬ p false 1 3 := fun t => c4457 h t _x14 _x34 _x37 _x4 _x3 _x2 _x1
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c803 h t h11 _x37 _x34 h2 h3
  have h13 : ¬ p true 0 1 := fun t => c39 h h1 t h11 _x37 _x34 h2
  have h14 : ¬ p true 2 6 := fun t => c805 h h5 h11 _x37 _x34 t h3
  have h15 : ¬ p true 0 2 := fun t => c95 h h1 t _x34 _x37 h11 h5
  have h16 : ¬ p true 4 6 := fun t => c777 h h11 h7 h2 h3 t _x37
  have h17 : ¬ p true 0 4 := fun t => c139 h h1 t _x37 h11 h7 h2
  exact c1161 h h13 h15 h9 h17 h12 h14 h8 h16
theorem c4459 (_x7 : p false 1 2) (_x6 : p false 0 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c346 h _x6 _x3 t _x7 _x14 _x21
  have h1 : ¬ p false 1 6 := fun t => c3960 h t _x14 _x7 _x21 _x4 _x3 _x2 _x1
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c811 h h3 h2 _x38 _x35 _x34 _x41
theorem c4460 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 0 6 := fun t => c733 h t h3 _x35 _x34 _x37 _x39
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c4459 h t h5 _x41 _x35 _x38 h0 h1 _x34 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c3994 h t _x38 h1 h7 _x39 _x41 _x42 _x4 _x3 _x2 _x1)
  exact c767 h h8 h7 _x35 _x38 _x37 _x41
theorem c4461 (_x41 : p true 4 6) (_x10 : p false 1 5) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 3 6 := fun t => c4460 h t _x41 _x35 _x38 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 1 2 := fun t => c268 h _x3 _x1 t h1 h0 h3
  have h5 : ¬ p false 1 6 := fun t => c332 h _x3 _x2 h1 _x10 t h3
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c767 h h7 h6 _x35 _x38 _x37 _x41
theorem c4462 (_x10 : p false 1 5) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 4 6 := fun t => c4461 h t _x10 _x35 _x38 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t h3 h0 h1
  have h5 : ¬ p false 1 6 := fun t => c452 h _x4 _x2 h1 _x10 t h3
  have h6 : ¬ p false 2 6 := fun t => c408 h _x4 _x1 _x10 h1 t h3
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  exact c839 h h8 h7 _x37 _x38 _x35 h9
theorem c4463 (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c4462 h t _x35 _x38 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c4460 h t _x41 _x35 _x38 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c268 h _x3 _x1 t h3 h2 h7
  have h9 : ¬ p false 1 3 := fun t => c284 h _x2 _x1 t h7 h2 h3
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h12 : ¬ p true 0 1 := fun t => c27 h h5 t h10 _x34 _x37 _x38
  have h13 : ¬ p true 1 6 := fun t => c767 h t h10 _x35 _x38 _x37 _x41
  have h14 : ¬ p true 0 4 := fun t => c139 h h5 t _x37 h11 h10 _x35
  have h15 : ¬ p true 2 6 := fun t => c783 h h1 h10 t _x41 _x37 _x38
  have h16 : ¬ p true 0 3 := fun t => c125 h h5 t _x37 _x34 h10 h1
  have h17 : ¬ p true 0 2 := fun t => c95 h h5 t _x34 _x37 h11 h1
  exact c1160 h h12 h17 h16 h14 h13 h15 h6 _x42
theorem c4464 (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 5 := fun t => c4462 h t _x35 h0 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p true 4 6 := fun t => c4463 h t _x35 h0 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 2 := fun t => c388 h _x4 _x1 t h2 h1 h6
  have h8 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t h6 h1 h2
  have h9 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 h2 h1 h6 t
  have h10 : ¬ p false 2 3 := fun t => c676 h _x4 _x3 t h2 h1 h6
  have h11 : ¬ p false 1 3 := fun t => c3853 h t h6 h1 h2 h7 _x4 _x3 _x2 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : ¬ p false 4 5 := fun t => c3856 h t _x17 h3 h9 h10 h8 h6 h2 h7 _x3 _x2 _x1
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h16 : ¬ p true 4 5 := fun t => c4412 h t h13 h12 h15 h4 _x42 h0 _x35 _x34 _x37
  exact c19 h h14 h16
theorem c4465 (_x8 : p false 1 3) (_x10 : p false 1 5) (_x7 : p false 1 2) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 6 := fun t => c344 h _x3 _x2 t _x21 _x10 _x8
  have h1 : ¬ p false 0 6 := fun t => c346 h t _x3 _x8 _x7 _x14 _x21
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  exact c737 h h3 _x26 _x38 _x37 _x34 h2
theorem c4466 (_x9 : p false 1 4) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c466 h t _x4 _x9 _x7 _x14 _x21
  have h1 : ¬ p false 2 6 := fun t => c464 h _x4 _x2 t _x21 _x10 _x9
  have h2 : ¬ p false 3 4 := fun t => c100 h _x3 _x2 _x14 _x10 _x9 t
  have h3 : ¬ p false 2 3 := fun t => c120 h _x4 _x3 t _x14 _x10 _x9
  exact c1716 h _x8 h3 h2 _x17 h0 _x11 h1 _x20
theorem c4467 (_x10 : p false 1 5) (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 6 := fun t => c3960 h t h5 _x7 h4 _x4 _x3 _x2 _x1
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c543 h h3 t h7 h0 _x37 h1
  have h9 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 _x7 h5 h4 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c643 h h3 t _x34 h0 h10 h1
  have h12 : ¬ p true 2 5 := fun t => c4464 h t _x17 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h13 : ¬ p false 1 3 := fun t => c4465 h t _x10 _x7 h1 h4 h5 _x34 _x37 h3 _x3 _x2
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c8 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c607 h h3 t h0 h7 h14 h1
  have h16 : ¬ p false 1 4 := fun t => c4466 h t h13 _x10 h6 _x7 _x20 _x17 h4 h5 _x4 _x3 _x2
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 0 6 := fun t => c617 h t h3 h1 _x37 h17 h7
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c474 h h19 _x4 t _x7 _x10 h4
  have h21 : ¬ p false 2 3 := fun t => c354 h h19 _x3 t _x7 _x10 h4
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1612 h h13 h21 _x17 h9 h16 h20 t _x20)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h24 : ¬ p false 2 6 := fun t => c392 h _x4 _x1 _x7 t h4 h22
  have h25 : ¬ p true 1 5 := fun t => c855 h h7 t h1 h23 _x34 h0
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c15 h h24 t)
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c1099 h h8 h11 h15 h18 h25 h12 t _x42)
  exact c815 h h7 h14 h1 h27 _x34 h26
theorem c4468 (_x7 : p false 1 2) (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : ¬ p true 2 5 := fun t => c4464 h t _x17 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 _x7 h4 h3 t
  have h8 : ¬ p false 1 6 := fun t => c3960 h t h4 _x7 h3 _x4 _x3 _x2 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 0 1 := fun t => c543 h h6 t h10 h0 _x37 h2
  have h12 : ¬ p false 1 5 := fun t => c4467 h t _x7 _x20 _x17 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c763 h h13 t _x34 h0 h9 h2
  have h15 : ¬ p true 0 3 := fun t => c569 h h6 t _x37 h0 h10 h13
  have h16 : ¬ p true 0 4 := fun t => c601 h h6 t _x37 h9 h10 h13
  have h17 : ¬ p true 2 3 := fun t => c855 h h10 h13 h2 t _x34 h0
  have h18 : ¬ p true 2 6 := fun t => c857 h h10 h13 h2 _x37 _x34 t
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p true 1 3 := fun t => c3226 h h11 h16 h15 h17 h14 h13 _x37 h18 h0 h1 t
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h22 : ¬ p false 4 5 := fun t => c680 h _x4 _x3 h19 h21 h3 t
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h20)
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c1874 h h5 h12 _x17 h22 t h8 h7 _x20)
  exact c346 h h24 _x3 h23 _x7 h4 h3
theorem c4469 (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 5 := fun t => c4464 h t _x17 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p false 1 2 := fun t => c4468 h t _x20 _x17 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p false 0 6 := fun t => c3860 h _x42 h0 h6 t _x4 _x3 _x2 _x1
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c3773 h t h5 _x42 h0 h7 _x4 _x3 _x2 _x1)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h11 : ¬ p true 2 3 := fun t => c735 h h10 h4 h1 t _x34 h5
  have h12 : ¬ p true 1 4 := fun t => c617 h h10 h4 h1 _x37 t h9
  have h13 : ¬ p true 1 5 := fun t => c491 h h10 h4 t h7 _x34 h5
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  exact c120 h _x4 _x3 h14 h2 h16 h15
theorem c4470 (_x17 : ¬ p false 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 2 5 := fun t => c4464 h t _x17 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c4469 h t _x17 _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 1 2 := fun t => c388 h _x4 _x1 t h1 h0 h6
  have h8 : ¬ p false 2 3 := fun t => c676 h _x4 _x3 t h1 h0 h6
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h10 : ¬ p false 0 6 := fun t => c3860 h _x42 h5 h7 t _x4 _x3 _x2 _x1
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : ¬ p true 4 6 := fun t => c735 h h12 h3 h4 h11 _x34 t
  have h14 : ¬ p true 1 6 := fun t => c381 h h12 h3 h4 h11 h9 t
  exact c3852 h h14 h13 _x42 h1 h9 _x4 _x3 _x2 _x1
theorem c4471 (_x35 : p true 2 5) (_x7 : p false 1 2) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c4470 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 2 6 := fun t => c272 h _x3 _x1 _x7 t h0 h1
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 6 := fun t => c3960 h t h4 _x7 h0 _x4 _x3 _x2 _x1
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 _x7 h4 h0 t
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 4 6 := fun t => c388 h _x4 _x1 _x7 h4 h0 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c4463 h h10 _x35 t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h14 : ¬ p true 0 3 := fun t => c703 h h12 t h8 h10 _x34 _x35
  have h15 : ¬ p true 0 1 := fun t => c423 h h12 t h6 h10 _x34 _x35
  exact c4381 h h8 h14 h15 h3 h6 _x7 h13 _x42 h1 _x35 _x34 _x37 h12 _x2
theorem c4473 (_x8 : p false 1 3) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 _x17 _x14 _x7 t
  have h1 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 _x14 t
  have h2 : ¬ p false 0 6 := fun t => c310 h t _x2 _x7 _x8 _x17 _x21
  exact c1816 h h0 _x13 _x16 h1 h2 _x11 _x15 _x18
theorem c4474 (_x33 : p true 2 3) (_x29 : p true 1 3) (_x35 : ¬ p true 2 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x30 : p true 1 4) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c3212 h _x30 _x33 _x29 _x35 _x39 _x34 _x37 _x32 t _x36 _x41)
  exact c3180 h _x33 _x37 _x32 _x39 _x30 _x34 h0 _x36 _x41 _x35 _x29
theorem c4475 (_x13 : ¬ p false 2 4) (_x7 : p false 1 2) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 5 := fun t => c4471 h t _x7 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c4470 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 2 6 := fun t => c272 h _x3 _x1 _x7 t h1 h2
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 6 := fun t => c3960 h t h5 _x7 h1 _x4 _x3 _x2 _x1
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 _x7 h5 h1 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c388 h _x4 _x1 _x7 h5 h1 t
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 h2 h5 _x7 t
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h5 h2 t
  have h15 : ¬ p false 1 3 := fun t => c4473 h t _x13 h3 h6 h8 h14 _x7 h2 h1 h5 _x4 _x3 _x2
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c4474 h t h16 h0 h9 _x37 h7 h11 h4 _x34 h13
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 0 6 := fun t => c262 h t _x1 _x7 h18 h2 h1
  have h20 : ¬ p false 4 5 := fun t => c24 h _x4 _x1 _x7 h18 h2 t
  exact c1816 h h12 _x13 h14 h20 h19 h6 h3 h8
theorem c4476 (_x7 : p false 1 2) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c4470 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 _x7 h2 h1 t
  have h4 : ¬ p false 2 6 := fun t => c272 h _x3 _x1 _x7 t h1 h0
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c4475 h t _x7 _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h0 h2 h7
  have h9 : ¬ p false 4 5 := fun t => c28 h _x3 _x1 _x7 h7 t h0
  have h10 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h0 t _x7 h7
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  exact c819 h h13 h11 h5 h6 _x34 h12
theorem c4477 (_x8 : p false 1 3) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4476 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c4470 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h4 h2 _x8 t
  have h8 : ¬ p false 4 6 := fun t => c508 h _x4 _x1 _x8 h2 h3 t
  have h9 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 h4 h3 t _x8
  have h10 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 _x8 t h3 h4
  have h11 : ¬ p false 2 6 := fun t => c280 h _x2 _x1 _x8 h2 h3 t
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h17 : ¬ p true 0 6 := fun t => c497 h t h6 _x35 _x34 h12 h14
  have h18 : ¬ p true 3 5 := fun t => c4463 h h13 _x35 t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  exact c3361 h h15 _x37 h13 h12 h18 _x8 _x42 h14 _x34 h16 _x35 h1 h19 _x2
theorem c4478 (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c4477 h t _x35 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p false 1 2 := fun t => c4476 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c4470 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c3852 h _x32 t _x42 h5 h3 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 2 6 := fun t => c300 h _x3 _x1 h6 t h5 h4
  have h9 : ¬ p true 3 5 := fun t => c4463 h h7 _x35 t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  exact c3348 h _x42 h9 h1 _x32 _x34 h10 _x35 h2 _x4 _x3 _x2 _x1
theorem c4479 (_x41 : p true 4 6) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c4478 h t _x35 _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p false 1 2 := fun t => c4476 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : ¬ p false 1 3 := fun t => c4477 h t _x35 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c139 h h2 t _x37 h6 h4 _x35
  have h8 : ¬ p true 0 1 := fun t => c39 h h2 t h6 _x37 _x34 _x35
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c4470 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h12 : ¬ p true 3 5 := fun t => c4463 h _x41 _x35 t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h13 : ¬ p true 2 6 := fun t => c3381 h _x41 _x37 h12 h6 _x42 h0 _x34 t _x35 h4 _x2 _x1
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c692 h _x4 _x3 h9 h11 h14 t
  have h16 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t h14 h11 h9
  have h17 : ¬ p false 2 4 := fun t => c696 h _x4 _x3 h9 h10 h14 t
  have h18 : ¬ p false 3 4 := fun t => c666 h _x4 _x2 h14 h10 h9 t
  have h19 : ¬ p false 3 6 := fun t => c4052 h h14 h16 h15 h18 h5 h17 h3 h11 t _x4 _x3 _x1
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 0 3 := fun t => c367 h h2 t h20 h0 h4 _x35
  have h22 : ¬ p true 0 6 := fun t => c733 h t h2 _x35 _x34 _x37 h20
  have h23 : ¬ p true 4 5 := fun t => c773 h h6 h4 _x35 t _x41 h20
  have h24 : ¬ p true 1 5 := fun t => c823 h t h6 h20 _x41 _x34 _x35
  exact c1093 h h8 h21 h7 h22 h24 h12 h23 _x42
theorem c4480 (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4476 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c4470 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c4479 h t _x35 _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 h2 h4 t h8
  have h10 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h4 h2 t h8
  have h11 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t h8 h3 h4
  have h12 : ¬ p false 1 5 := fun t => c4446 h t h1 _x42 h2 h8 _x35 _x34 _x37 h6 _x4 _x3 _x1
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  exact c841 h h16 h15 _x37 h14 h13 _x35
theorem c4481 (_x8 : p false 1 3) (_x40 : ¬ p true 4 5) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 _x14 _x17 _x8 t
  have h3 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 _x8 t _x21 _x14
  have h4 : ¬ p false 2 6 := fun t => c280 h _x2 _x1 _x8 _x17 _x21 t
  have h5 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 h1 h0
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h10 : ¬ p true 0 1 := fun t => c171 h _x27 t h6 _x37 h9 h8
  have h11 : ¬ p true 3 5 := fun t => c617 h _x27 _x26 t _x37 h6 _x32
  exact c4316 h h7 h10 _x31 _x24 h9 _x40 _x28 _x35 h6 _x37 h11 _x27
theorem c4482 (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x29 : p true 1 3) (_x40 : ¬ p true 4 5) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 1 := fun t => c147 h _x27 t _x28 _x34 _x37 _x39
  exact c3833 h _x23 h0 _x24 _x34 _x40 _x31 _x39 _x29 _x42 _x35 _x28
theorem c4483 (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4476 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : ¬ p true 2 5 := fun t => c4480 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h2 : ¬ p false 0 6 := fun t => c3860 h _x42 h1 h0 t _x4 _x3 _x2 _x1
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c4470 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c3773 h t _x41 _x42 h1 h4 _x4 _x3 _x2 _x1)
  have h11 : ¬ p true 1 5 := fun t => c491 h h3 h9 t h4 _x34 _x41
  have h12 : ¬ p true 0 3 := fun t => c245 h h3 t _x37 _x34 h4 h10
  have h13 : ¬ p true 4 5 := fun t => c501 h h3 h9 t _x34 h4 h10
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h15 : ¬ p false 1 3 := fun t => c4481 h t h13 h12 h11 h10 h3 h1 h4 h5 h6 h7 _x37 h9 _x4 _x2 _x1
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c191 h h3 t h4 h16 _x37 _x41
  have h18 : ¬ p true 3 6 := fun t => c4482 h t h17 h16 h13 h12 h11 h3 h1 h4 _x42 _x34 _x37
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c584 h _x4 _x3 h19 h6 h14 t
  have h21 : ¬ p false 2 3 := fun t => c296 h _x2 _x1 h14 h6 h19 t
  have h22 : ¬ p false 2 6 := fun t => c288 h _x3 _x1 h14 h7 t h19
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h26 : ¬ p true 3 5 := fun t => c617 h h3 h9 t _x37 h23 h10
  exact c3802 h h26 h13 h4 _x37 h25 h24 _x34 h16 h10 _x41 _x42 h1
theorem c4484 (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c4470 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 1 2 := fun t => c4476 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c4480 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h5 : ¬ p true 4 6 := fun t => c4483 h t _x42 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c3852 h t h5 _x42 h0 h3 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h0 h1 t h6
  have h9 : ¬ p true 3 6 := fun t => c3858 h t h7 h6 _x42 h4 h2 _x4 _x3 _x2 _x1
  exact c18 h h8 h9
theorem c4485 (_x11 : p false 1 6) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 1 4 := fun t => c4370 h t _x7 h1 h0 _x41 _x35 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : ¬ p false 5 6 := fun t => c3960 h _x11 h4 _x7 t _x4 _x3 _x2 _x1
  have h7 : ¬ p true 3 6 := fun t => c4371 h t h2 h6 _x7 h1 _x17 _x41 _x35 _x34 _x37 h5 _x4 _x3
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c332 h _x3 _x2 h4 t _x11 h8
  have h10 : ¬ p false 2 4 := fun t => c246 h _x4 _x3 h8 _x11 _x7 t
  have h11 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 _x7 _x11 h8 t
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c1764 h h2 h10 h11 t h5 h9 _x17 h6)
  have h14 : ¬ p false 4 5 := fun t => c652 h _x3 _x2 h4 t h13 h8
  have h15 : ¬ p false 2 3 := fun t => c236 h _x4 _x3 t _x7 _x11 h13
  have h16 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t h8 h13
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  exact c3104 h h18 _x37 h12 h0 _x34 h3 h17 _x41 _x35 h19
theorem c4486 (_x41 : p true 4 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 1 4 := fun t => c4370 h t _x7 h1 h0 _x41 _x35 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c4485 h t _x41 _x7 _x35 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c803 h h8 t _x37 _x34 _x35 h1
  have h10 : ¬ p true 0 6 := fun t => c617 h t h4 h0 _x37 h6 h8
  have h11 : ¬ p true 2 6 := fun t => c839 h h8 h6 _x37 h0 _x35 t
  have h12 : ¬ p true 3 6 := fun t => c831 h h8 h6 _x34 _x35 h0 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h10)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h17 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 _x7 h13 h16 t
  have h18 : ¬ p false 2 4 := fun t => c254 h h14 _x4 t _x7 h13 h16
  have h19 : ¬ p false 5 6 := fun t => c4459 h _x7 h14 _x41 _x35 h0 t h2 _x34 _x4 _x3 _x2 _x1
  have h20 : ¬ p false 1 5 := fun t => c350 h h14 _x3 h13 t h2 h15
  have h21 : ¬ p false 3 4 := fun t => c258 h h14 _x4 t h13 _x7 h15
  exact c1764 h h5 h18 h21 h17 h3 h20 _x17 h19
theorem c4487 (_x39 : p true 3 6) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 1 4 := fun t => c829 h h0 t _x34 h2 _x39 _x42
  have h4 : ¬ p true 2 6 := fun t => c2973 h _x34 _x42 h2 _x35 t h1 _x39 _x38 _x37
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h7 : ¬ p false 3 6 := fun t => c196 h _x3 _x2 _x7 h5 _x20 t
  have h8 : ¬ p false 1 3 := fun t => c224 h _x3 _x2 h6 _x20 h5 t
  exact c1664 h h8 _x12 _x16 h7 _x5 _x10 _x19 _x21
theorem c4488 (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x7 : p false 1 2) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 h0 t h1
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 _x7 h5 h1 t
  have h7 : ¬ p false 2 3 := fun t => c236 h _x4 _x3 t _x7 h5 h1
  have h8 : ¬ p false 4 5 := fun t => c424 h _x2 _x1 h5 h1 t h0
  have h9 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 h0 t h5 h1
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h13 : ¬ p true 3 6 := fun t => c4487 h t h9 h8 h7 h6 h2 h1 _x7 _x35 _x38 h3 _x34 _x37 h4 _x3 _x2
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 _x7 t h1 h14
  have h16 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t h14 h1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  have h19 : ¬ p true 2 6 := fun t => c837 h h12 h17 _x37 h10 t h3
  exact c3741 h h11 _x32 h18 h13 _x41 _x34 h17 h12 _x38 h19 h10 _x35
theorem c4489 (_x7 : p false 1 2) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 4 6 := fun t => c4486 h t _x7 _x35 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c4488 h t h4 _x7 _x35 h0 _x34 _x37 _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 1 3 := fun t => c803 h h6 t _x37 _x34 _x35 h1
  have h8 : ¬ p true 1 2 := fun t => c755 h h6 t _x34 _x37 h0 h1
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h10 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 h9 t h5
  have h11 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 h9 _x7 t h5
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : ¬ p true 0 2 := fun t => c637 h h3 t _x34 _x37 h12 h1
  have h15 : ¬ p true 0 6 := fun t => c733 h t h3 _x35 _x34 _x37 h12
  have h16 : ¬ p true 1 5 := fun t => c853 h h6 t _x35 _x34 _x37 h12
  have h17 : ¬ p true 1 4 := fun t => c831 h h6 t _x34 _x35 h0 h12
  have h18 : ¬ p true 0 3 := fun t => c685 h h3 t _x37 _x34 h13 h1
  have h19 : ¬ p true 0 4 := fun t => c721 h h3 t _x37 h12 h13 _x35
  exact c906 h h14 h18 h19 h15 h8 h7 h17 h16
theorem c4490 (_x41 : p true 4 6) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 1 2 := fun t => c4489 h t _x35 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 1 6 := fun t => c755 h t h3 _x34 _x37 h1 h0
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c4374 h t h3 h0 h1 _x41 _x35 _x34 _x37 h8 _x4 _x2
  have h10 : ¬ p true 1 3 := fun t => c777 h t h3 _x35 h0 _x41 _x37
  have h11 : ¬ p false 5 6 := fun t => c3861 h t h1 h5 _x41 h0 h6 h3 _x4 _x3 _x2 _x1
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h14 : ¬ p false 1 5 := fun t => c332 h _x3 _x2 h6 t h5 h12
  have h15 : ¬ p false 1 4 := fun t => c4375 h t h12 h5 h10 h0 h1 _x41 _x35 _x34 _x37 h8 _x4 _x2
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : ¬ p true 2 6 := fun t => c783 h h16 h3 t _x41 _x37 h1
  have h19 : ¬ p false 4 6 := fun t => c4443 h h17 h3 h0 h1 t _x35 _x34 _x37 h8 _x4 _x2
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 h13 h5 h20 t
  have h22 : ¬ p false 3 4 := fun t => c218 h _x4 _x2 h20 h5 h13 t
  exact c1764 h h15 h21 h22 h19 h7 h14 _x17 h11
theorem c4491 (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 1 2 := fun t => c4489 h t _x35 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c755 h t h6 _x34 _x37 h0 h1
  have h8 : ¬ p true 0 1 := fun t => c27 h h4 t h6 _x34 _x37 h0
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : ¬ p true 4 6 := fun t => c4490 h t _x35 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 1 4 := fun t => c4443 h t h6 h1 h0 h11 _x35 _x34 _x37 h4 _x4 _x2
  have h13 : ¬ p false 4 5 := fun t => c424 h _x2 _x1 h9 h11 t h2
  have h14 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 h2 t h9 h11
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h18 : ¬ p true 3 6 := fun t => c757 h h17 h6 _x34 _x37 t h1
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 2 3 := fun t => c176 h _x2 _x1 h15 h11 h19 t
  have h21 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t h15 h9 h19
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : ¬ p false 1 3 := fun t => c4444 h t h20 h21 h14 h15 h9 h5 _x17 h11 h3 _x4 _x3 _x2
  have h24 : p true 1 3 := Classical.byContradiction (fun t => c8 h h23 t)
  have h25 : ¬ p true 2 6 := fun t => c789 h h24 h6 t h1 h16 _x37
  exact c3724 h h8 h18 h6 _x34 h17 _x37 h16 h22 h7 h24 h10 h25 _x35
theorem c4492 (_x11 : p false 1 6) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c484 h t _x4 _x19 _x14 _x7 _x11
  have h1 : ¬ p false 2 6 := fun t => c420 h _x4 _x1 _x11 t _x14 _x19
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c737 h h2 _x26 _x38 _x37 _x34 h3
theorem c4493 (_x36 : p true 2 6) (_x7 : p false 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 4 5 := fun t => c2317 h h2 _x37 h4 _x39 t _x41 h3
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 h0 h6
  have h8 : ¬ p true 2 5 := fun t => c4491 h t _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h9 : ¬ p true 0 6 := fun t => c737 h t h2 h4 _x37 _x34 _x36
  have h10 : ¬ p false 0 6 := fun t => c3214 h _x39 _x34 h5 _x36 _x41 h8 h7 _x7 t _x4 _x3 _x2 _x1
  exact c6 h h10 h9
theorem c4494 (_x10 : p false 1 5) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c116 h _x4 _x3 t _x7 _x10 _x19
  have h1 : ¬ p false 0 6 := fun t => c482 h t _x4 _x19 _x10 _x7 _x15
  exact c1714 h _x8 h0 _x16 _x17 h1 _x11 _x20 _x21
theorem c4495 (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c569 h _x26 t _x37 _x41 _x32 _x31
  have h1 : ¬ p true 2 3 := fun t => c855 h _x32 _x31 _x38 t _x34 _x41
  exact c3226 h _x22 _x25 h0 h1 _x28 _x31 _x37 _x36 _x41 _x35 _x29
theorem c4496 (_x7 : p false 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 4 5 := fun t => c2317 h h1 _x37 h3 _x39 t _x41 h2
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 2 5 := fun t => c4491 h t _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 h7 h5
  have h9 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 h7 h5 t
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h11 : ¬ p true 0 1 := fun t => c505 h h1 t h10 _x37 _x41 h2
  have h12 : ¬ p true 1 2 := fun t => c765 h h10 t _x34 _x41 h2 h3
  have h13 : ¬ p false 1 6 := fun t => c4492 h t _x7 h5 h3 h7 _x34 _x37 h1 _x4 _x1
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 0 4 := fun t => c597 h h1 t _x37 h10 h14 h2
  have h16 : ¬ p true 2 6 := fun t => c4493 h t _x7 _x39 _x41 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 _x7 h17 t h5
  have h19 : ¬ p true 1 5 := fun t => c4495 h t h16 h15 h14 h12 h11 h10 _x41 h6 h3 _x34 _x37 h1
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c408 h _x4 _x1 h20 h7 h17 t
  exact c4494 h h20 h21 h18 h17 h13 h9 h8 _x7 h5 _x17 _x4 _x3
theorem c4497 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c2317 h h4 _x37 h0 _x39 t _x41 h1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 1 2 := fun t => c4496 h t _x39 _x41 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c755 h t h8 _x34 _x37 h0 h1
  have h10 : ¬ p true 1 3 := fun t => c765 h t h8 _x34 _x41 h1 h0
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h13 : ¬ p false 2 6 := fun t => c420 h _x4 _x1 h11 t h2 h6
  have h14 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 h2 h6 t h12
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  exact c787 h h16 h8 h15 h1 h0 _x37
theorem c4498 (_x36 : p true 2 6) (_x8 : p false 1 3) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x17 : ¬ p false 3 5) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 _x7 _x8 _x18 t
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 0 3 := fun t => c685 h h2 t _x37 _x34 _x36 _x42
  have h4 : ¬ p true 0 6 := fun t => c737 h t h2 h1 _x37 _x34 _x36
  have h5 : ¬ p true 0 2 := fun t => c663 h h2 t _x36 _x41 _x37 h1
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h7 : ¬ p false 1 5 := fun t => c330 h h6 _x2 _x14 t _x8 _x18
  have h8 : ¬ p false 2 4 := fun t => c254 h h6 _x4 t _x7 _x8 _x18
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : ¬ p true 1 6 := fun t => c857 h t h9 h1 _x37 _x34 _x36
  have h11 : ¬ p true 1 2 := fun t => c783 h h9 t _x36 _x41 _x37 h1
  have h12 : ¬ p true 1 3 := fun t => c805 h h9 t _x37 _x34 _x36 _x42
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 _x7 h13 _x18 t
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c1764 h t h8 h14 h0 _x5 h7 _x17 _x21)
  have h16 : ¬ p false 2 3 := fun t => c208 h _x4 _x2 t _x18 h13 h15
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 1 4 := fun t => c847 h h9 t _x41 _x36 h17 h1
  have h19 : ¬ p true 0 4 := fun t => c727 h h2 t _x41 _x36 h17 h1
  exact c905 h h5 h3 h19 h4 h11 h12 h18 h10
theorem c4499 (_x8 : p false 1 3) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4497 h t _x41 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 h2 t h1
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 _x7 _x8 h1 t
  have h7 : ¬ p true 2 6 := fun t => c4498 h t _x8 h3 _x7 h1 _x41 _x17 h4 h2 _x34 _x37 h5 _x4 _x2
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 h8 h1 t
  have h10 : ¬ p false 1 4 := fun t => c248 h _x4 _x3 h1 h8 _x7 t
  have h11 : ¬ p false 1 5 := fun t => c288 h _x3 _x1 t h2 h8 h1
  have h12 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 _x8 h1 h8 t
  exact c1764 h h10 h12 h9 h6 h5 h11 _x17 h3
theorem c4500 (_x36 : p true 2 6) (_x8 : ¬ p false 1 3) (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 6 := fun t => c737 h t _x26 h1 _x37 _x34 _x36
  have h3 : ¬ p true 1 4 := fun t => c817 h t h0 h1 _x42 _x36 _x34
  have h4 : ¬ p true 1 5 := fun t => c805 h t h0 _x37 _x34 _x36 _x42
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h8 : ¬ p false 4 6 := fun t => c450 h h5 _x2 _x14 h7 h6 t
  have h9 : ¬ p false 2 6 := fun t => c470 h h5 _x4 h6 h7 _x14 t
  have h10 : ¬ p false 3 4 := fun t => c100 h _x3 _x2 _x14 h7 h6 t
  have h11 : ¬ p false 2 3 := fun t => c120 h _x4 _x3 t _x14 h7 h6
  have h12 : ¬ p false 1 6 := fun t => c332 h _x3 _x2 _x14 h7 t _x18
  exact c1712 h _x8 h11 h10 _x17 h12 h9 h8 _x21
theorem c4501 (_x7 : p false 1 2) (_x41 : p true 4 6) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4497 h t _x41 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c4491 h t _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 h5 t h1
  have h9 : ¬ p false 1 3 := fun t => c4499 h t _x7 _x41 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c4500 h t h9 h8 h1 _x17 h4 h5 _x34 _x37 h7 _x4 _x3 _x2
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c700 h _x4 _x3 h1 h12 h5 t
  have h14 : ¬ p false 3 4 := fun t => c150 h _x4 _x1 _x7 h12 h1 t
  have h15 : ¬ p false 1 4 := fun t => c248 h _x4 _x3 h1 h12 _x7 t
  have h16 : ¬ p false 1 5 := fun t => c288 h _x3 _x1 t h5 h12 h1
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : ¬ p true 0 6 := fun t => c615 h t h7 h3 h10 h18 _x41
  have h21 : ¬ p true 0 3 := fun t => c553 h h7 t h10 h18 _x41 h4
  have h22 : ¬ p true 2 3 := fun t => c793 h h19 h10 t _x34 _x41 h4
  have h23 : ¬ p true 1 6 := fun t => c3238 h h20 h21 _x37 h19 h4 h3 t _x34 h17 h11 _x41 h2 h10
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h26 : ¬ p false 4 6 := fun t => c236 h _x4 _x3 h24 _x7 h25 t
  have h27 : ¬ p false 2 4 := fun t => c182 h _x4 _x1 h25 h1 h24 t
  exact c1764 h h15 h27 h14 h26 h6 h16 _x17 h8
theorem c4502 (_x41 : p true 4 6) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : ¬ p true 3 6 := fun t => c4497 h t _x41 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c4501 h t _x41 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c755 h t h7 _x34 _x37 h0 h1
  have h9 : ¬ p true 1 3 := fun t => c765 h t h7 _x34 _x41 h1 h0
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h12 : ¬ p false 5 6 := fun t => c3861 h t h0 h10 _x41 h1 h2 h7 _x4 _x3 _x2 _x1
  have h13 : ¬ p false 1 5 := fun t => c332 h _x3 _x2 h2 t h10 h5
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c783 h h14 h7 t _x41 _x37 h0
  have h16 : ¬ p true 2 3 := fun t => c745 h h14 h7 t _x37 _x41 h1
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : ¬ p false 4 6 := fun t => c156 h _x4 _x1 h11 h18 h17 t
  have h20 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 h17 h5 h11 t
  have h21 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 h11 h5 h17 t
  have h22 : ¬ p false 3 4 := fun t => c218 h _x4 _x2 h17 h10 h11 t
  exact c1764 h h20 h21 h22 h19 h3 h13 _x17 h12
theorem c4503 (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x27 : ¬ p true 0 6) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x20 : p false 4 6) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 _x14 t h0 _x20
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : ¬ p true 1 2 := fun t => c757 h h2 t _x34 _x37 _x39 _x42
  have h4 : ¬ p true 1 4 := fun t => c833 h h2 t _x34 _x36 _x39 _x38
  have h5 : ¬ p true 1 3 := fun t => c805 h h2 t _x37 _x34 _x36 _x42
  exact c905 h _x23 _x24 _x25 _x27 h3 h5 h4 _x32
theorem c4504 (_x8 : p false 1 3) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x20 : p false 4 6) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 _x14 t
  have h1 : ¬ p false 3 6 := fun t => c192 h _x4 _x2 _x7 _x8 t _x20
  have h2 : ¬ p false 2 6 := fun t => c228 h _x4 _x3 _x8 _x7 t _x20
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h5 : ¬ p true 0 2 := fun t => c637 h _x26 t _x34 _x37 h3 _x42
  have h6 : ¬ p true 0 3 := fun t => c685 h _x26 t _x37 _x34 h4 _x42
  have h7 : ¬ p true 0 6 := fun t => c737 h t _x26 _x38 _x37 _x34 h4
  have h8 : ¬ p true 0 4 := fun t => c713 h _x26 t _x34 h4 h3 _x38
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h10 : ¬ p false 3 4 := fun t => c190 h h9 _x2 _x7 _x8 t _x20
  have h11 : ¬ p false 2 4 := fun t => c226 h h9 _x3 _x8 _x7 t _x20
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c4503 h t h8 h7 h6 h5 h4 h3 _x20 _x38 _x42 _x14 _x34 _x37 _x4 _x2)
  have h13 : ¬ p true 1 5 := fun t => c857 h h12 t _x38 _x37 _x34 h4
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c452 h _x4 _x2 _x14 h14 t _x20
  have h16 : ¬ p false 1 4 := fun t => c450 h h9 _x2 _x14 h14 t _x20
  exact c1812 h h16 h11 h10 h0 h15 h2 h1 _x21
theorem c4505 (_x36 : p true 2 6) (_x29 : p true 1 3) (_x20 : p false 4 6) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c737 h t _x26 _x38 _x37 _x34 _x36
  have h1 : ¬ p true 1 4 := fun t => c817 h t _x29 _x38 _x42 _x36 _x34
  have h2 : ¬ p true 1 5 := fun t => c805 h t _x29 _x37 _x34 _x36 _x42
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  exact c450 h h3 _x2 _x14 h5 h4 _x20
theorem c4506 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c4502 h t _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 h2 t h1
  have h8 : ¬ p false 1 3 := fun t => c4504 h t h7 _x7 h1 h6 h5 h2 _x34 _x37 h4 _x4 _x3 _x2
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c4505 h t h9 h1 h6 h5 h2 _x34 _x37 h4 _x2
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t h2 h11 h1
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p false 3 4 := fun t => c152 h _x3 _x1 _x7 h11 h1 t
  have h15 : ¬ p false 4 5 := fun t => c4492 h _x11 _x7 t h6 h2 _x34 _x37 h4 _x4 _x1
  have h16 : ¬ p false 2 3 := fun t => c236 h _x4 _x3 t _x7 _x11 h1
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c1664 h h8 h16 h14 t h3 h12 h15 h7)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 _x7 t h1 h17
  have h20 : ¬ p true 1 4 := fun t => c829 h h13 t _x34 h18 _x39 h5
  exact c9 h h19 h20
theorem c4507 (_x33 : p true 2 3) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 1 4 := fun t => c827 h _x32 t _x34 _x33 _x38 _x42
  have h1 : ¬ p true 4 5 := fun t => c859 h _x32 _x31 t _x34 _x33 _x39
  exact c1499 h _x23 _x28 _x35 _x36 _x25 h0 h1 _x41
theorem c4508 (_x39 : p true 3 6) (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 4 6 := fun t => c4502 h t _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 h2 t h6
  have h8 : ¬ p false 1 3 := fun t => c4504 h t h7 _x7 h6 h4 h3 h2 _x34 _x37 h1 _x4 _x3 _x2
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c4505 h t h9 h6 h4 h3 h2 _x34 _x37 h1 _x2
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t h2 h11 h6
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c95 h h1 t _x34 _x37 h9 h13
  have h15 : ¬ p true 2 5 := fun t => c4491 h t _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h16 : ¬ p true 1 2 := fun t => c757 h h13 t _x34 _x37 _x39 h3
  have h17 : ¬ p false 1 6 := fun t => c4506 h t _x39 _x7 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c597 h h1 t _x37 h9 h18 h3
  have h20 : ¬ p true 2 3 := fun t => c4507 h t h19 h18 h16 _x39 h14 h13 h10 h5 h15 h4 h3 _x34
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c174 h _x3 _x1 t h6 h11 h21
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h24 : ¬ p true 0 1 := fun t => c517 h h1 t h23 _x37 _x39 h3
  have h25 : ¬ p true 0 6 := fun t => c613 h t h1 h13 h23 _x37 _x39
  have h26 : ¬ p true 0 3 := fun t => c565 h h1 t _x37 h23 h18 h3
  exact c954 h h24 h26 h19 h25 h16 h20 h15 h10
theorem c4509 (_x7 : p false 1 2) (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c4502 h t _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c4491 h t _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 h5 t h1
  have h9 : ¬ p false 1 3 := fun t => c4504 h t h8 _x7 h1 h3 h4 h5 _x34 _x37 h7 _x4 _x3 _x2
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c4505 h t h10 h1 h3 h4 h5 _x34 _x37 h7 _x2
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t h5 h12 h1
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 0 2 := fun t => c95 h h7 t _x34 _x37 h10 h14
  have h16 : ¬ p true 3 6 := fun t => c4508 h t _x7 _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c652 h _x3 _x2 h5 t h1 h17
  have h19 : ¬ p false 1 4 := fun t => c196 h _x3 _x2 _x7 t h1 h17
  have h20 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t h17 h1
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h24 : ¬ p true 0 1 := fun t => c47 h h7 t h22 _x34 h23 h3
  have h25 : ¬ p true 1 6 := fun t => c3277 h _x34 h14 h3 _x37 h11 t h21 h22 h1 h2 h10 _x7 _x4 _x1
  have h26 : ¬ p true 0 4 := fun t => c137 h h7 t _x34 h23 h10 h14
  have h27 : ¬ p true 0 3 := fun t => c119 h h7 t h23 _x34 h22 h14
  exact c1161 h h24 h15 h27 h26 h25 h11 h16 h0
theorem c4510 (_x8 : p false 1 3) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x10 : ¬ p false 1 5) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x7 : ¬ p false 1 2) (_x41 : ¬ p true 4 6) (_x17 : ¬ p false 3 5) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 _x8 h0 h4 t
  have h9 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 h2 h4
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : ¬ p false 1 4 := fun t => c4444 h _x8 h9 h8 _x10 t h2 _x7 _x17 h4 h6 _x4 _x3 _x2
  have h12 : ¬ p true 0 4 := fun t => c141 h h7 t _x37 h10 h3 h1
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : ¬ p true 2 6 := fun t => c837 h h1 h13 _x37 h10 t _x42
  have h15 : ¬ p true 0 2 := fun t => c75 h h7 t h3 h13 _x37 h5
  exact c1161 h _x22 h15 _x24 h12 _x32 h14 _x39 _x41
theorem c4511 (_x17 : ¬ p false 3 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 4 6 := fun t => c4502 h t _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 2 := fun t => c4509 h t _x17 _x34 _x37 _x4 _x3 _x2 _x1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c755 h t h8 _x34 _x37 h4 h0
  have h10 : ¬ p true 0 1 := fun t => c27 h h3 t h8 _x34 _x37 h4
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 4 5 := fun t => c424 h _x2 _x1 h11 h6 t h1
  have h13 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 h1 t h11 h6
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : ¬ p true 3 6 := fun t => c757 h h15 h8 _x34 _x37 t h0
  have h17 : ¬ p true 0 3 := fun t => c125 h h3 t _x37 _x34 h8 h15
  have h18 : ¬ p false 1 3 := fun t => c4510 h t h17 h16 h13 h10 h9 h7 h5 _x17 h0 _x37 _x4 _x3 _x2 _x1
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c8 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c4505 h t h19 h6 h4 h0 h1 _x34 _x37 h3 _x2
  have h21 : ¬ p true 0 4 := fun t => c135 h h3 t _x34 h8 h19 h4
  have h22 : ¬ p true 0 2 := fun t => c71 h h3 t h8 h19 _x37 h14
  exact c1161 h h10 h22 h17 h21 h9 h20 h16 h5
theorem c4512 (_x18 : p false 3 6) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t _x18 _x17 _x14
  have h1 : ¬ p false 0 6 := fun t => c266 h t _x1 _x7 _x14 _x17 _x18
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  exact c617 h h3 _x26 _x38 _x37 _x30 h2
theorem c4513 (_x38 : p true 3 5) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c4512 h t _x38 _x30 _x7 _x17 _x14 _x37 _x26 _x2 _x1
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p true 4 5 := fun t => c2317 h _x26 _x37 _x38 h1 t _x41 _x42
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c4492 h t _x7 h3 _x38 _x14 _x34 _x37 _x26 _x4 _x1
  have h5 : ¬ p false 2 3 := fun t => c24 h _x4 _x1 _x7 t _x17 h3
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  exact c827 h h6 _x30 _x34 h7 _x38 _x42
theorem c4514 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c4511 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 h4 h2 _x7 t
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c4513 h t _x41 h6 _x7 h4 h3 h2 _x34 _x37 h1 _x4 _x2 _x1
  have h8 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h2 h4 t
  have h9 : ¬ p false 5 6 := fun t => c3960 h _x11 h2 _x7 t _x4 _x3 _x2 _x1
  have h10 : ¬ p false 2 6 := fun t => c300 h _x3 _x1 _x11 t h2 h4
  have h11 : ¬ p false 3 6 := fun t => c304 h _x2 _x1 _x11 t h4 h2
  have h12 : ¬ p false 0 6 := fun t => c364 h t _x3 h4 h2 _x7 _x11
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h15 : ¬ p true 0 3 := fun t => c685 h h1 t _x37 _x34 h13 h3
  have h16 : ¬ p true 2 5 := fun t => c733 h h14 h1 t _x34 _x37 _x39
  have h17 : ¬ p true 1 5 := fun t => c493 h h14 h1 t h6 _x34 h13
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c126 h _x4 _x3 h4 h18 _x7 t
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1813 h h5 h19 h8 t h12 h10 h11 h9)
  have h21 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 h2 h20
  have h22 : ¬ p false 2 3 := fun t => c24 h _x4 _x1 _x7 t h4 h20
  have h23 : p true 1 3 := Classical.byContradiction (fun t => c8 h h21 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : ¬ p true 0 4 := fun t => c589 h h1 t h6 h23 _x39 h3
  have h26 : ¬ p true 4 5 := fun t => c619 h h14 h1 t h6 h23 _x39
  exact c3207 h h25 h15 h7 h17 h6 h24 _x39 _x34 h26 _x41 h16 h23
theorem c4515 (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x8 : p false 1 3) (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 _x14 t
  have h1 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 _x17 _x14 _x7 t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c1812 h h1 _x13 _x16 h0 _x11 _x15 _x18 t)
  exact c4473 h _x8 _x13 _x15 _x11 _x18 _x16 _x7 _x17 h2 _x14 _x4 _x3 _x2
theorem c4516 (_x18 : ¬ p false 3 6) (_x8 : p false 1 3) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 _x14 t
  have h1 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 _x8 _x17 _x14 t
  have h2 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 _x14 _x17 t
  have h3 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 _x17 _x14 _x7 t
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c4515 h t _x18 h1 _x8 _x11 h2 _x7 _x17 _x14 _x4 _x3 _x2)
  have h5 : ¬ p false 0 6 := fun t => c278 h t _x1 _x8 _x17 _x14 h4
  have h6 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 _x8 _x17 t h4
  exact c1814 h h3 h1 h2 h0 h5 _x11 _x18 h6
theorem c4517 (_x8 : p false 1 3) (_x11 : ¬ p false 1 6) (_x39 : p true 3 6) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c4511 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 h1 h0 _x7 t
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h0 h1 t
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 _x8 h1 h0 t
  have h8 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 h0 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c4516 h t _x8 _x11 _x7 h1 h0 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 0 6 := fun t => c266 h t _x1 _x7 h0 h1 h9
  have h11 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 h0 t h9
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c1815 h h2 h7 h4 h8 h10 _x11 t h11)
  have h14 : ¬ p false 1 5 := fun t => c288 h _x3 _x1 t h0 h13 h9
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  exact c613 h h12 h6 h15 h3 _x37 _x39
theorem c4518 (_x36 : p true 2 6) (_x18 : ¬ p false 3 6) (_x29 : p true 1 3) (_x11 : ¬ p false 1 6) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p true 0 4 := fun t => c597 h _x26 t _x37 _x29 h0 _x42
  have h2 : ¬ p true 2 5 := fun t => c803 h h0 _x29 _x37 _x34 t _x42
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 0 3 := fun t => c565 h _x26 t _x37 h3 h0 _x42
  have h5 : ¬ p true 0 1 := fun t => c517 h _x26 t h3 _x37 _x39 _x42
  have h6 : ¬ p true 0 2 := fun t => c637 h _x26 t _x34 _x37 _x39 _x42
  have h7 : ¬ p true 2 3 := fun t => c4474 h t _x29 h2 _x39 _x37 h0 _x41 _x36 _x34 h3
  have h8 : ¬ p true 1 5 := fun t => c805 h t _x29 _x37 _x34 _x36 _x42
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c1111 h h5 h6 h4 h1 h8 h2 _x38 t)
  have h12 : ¬ p false 4 5 := fun t => c24 h _x4 _x1 _x7 h9 _x17 t
  have h13 : ¬ p false 2 4 := fun t => c62 h _x4 _x1 h10 _x17 h9 t
  have h14 : ¬ p true 0 6 := fun t => c621 h t _x26 h11 _x37 _x29 h0
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c354 h h15 _x3 h9 _x7 h10 t
  have h17 : ¬ p false 2 6 := fun t => c290 h h15 _x1 h10 _x17 h9 t
  exact c1812 h _x9 h13 _x16 h12 _x11 h17 _x18 h16
theorem c4519 (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c621 h _x27 _x26 t _x37 _x29 _x32
  have h1 : ¬ p true 1 5 := fun t => c613 h _x27 _x26 t _x30 _x37 _x39
  exact c1111 h _x22 _x23 _x24 _x25 h1 _x35 _x38 h0
theorem c4520 (_x36 : ¬ p true 2 6) (_x28 : ¬ p true 1 2) (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 1 5 := fun t => c362 h h0 _x3 _x17 t _x7 h1
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c954 h _x22 _x24 _x25 _x27 _x28 t _x35 _x36)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  exact c793 h h4 _x29 h3 _x34 _x41 _x42
theorem c4521 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c4511 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 h4 h2 _x7 t
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c4513 h t _x41 h6 _x7 h4 h3 h2 _x34 _x37 h1 _x4 _x2 _x1
  have h8 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h2 h4 t
  have h9 : ¬ p true 0 2 := fun t => c637 h h1 t _x34 _x37 _x39 h3
  have h10 : ¬ p true 0 1 := fun t => c517 h h1 t h6 _x37 _x39 h3
  have h11 : ¬ p false 1 6 := fun t => c4514 h t _x39 _x41 _x7 _x34 _x37 _x4 _x3 _x2 _x1
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c565 h h1 t _x37 h6 h12 h3
  have h14 : ¬ p false 1 3 := fun t => c4517 h t h11 _x39 _x7 _x34 _x37 _x4 _x3 _x2 _x1
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c803 h h12 h15 _x37 _x34 t h3
  have h17 : ¬ p true 0 4 := fun t => c597 h h1 t _x37 h15 h12 h3
  have h18 : ¬ p true 0 6 := fun t => c4519 h t h17 h16 h15 h13 h12 h10 h9 _x39 h7 h6 _x37 h1
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h20 : ¬ p true 1 2 := fun t => c3910 h _x37 h15 _x34 _x39 h6 h7 h12 _x41 h3 h16 t h19 _x4
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c4520 h t h20 h18 h17 h16 h15 h13 h10 _x41 _x7 h4 h3 _x34 _x3)
  have h22 : ¬ p false 3 6 := fun t => c266 h h19 _x1 _x7 h2 h4 t
  exact c4518 h h21 h22 h15 h11 _x39 h7 _x41 h8 h5 _x7 h4 h3 _x34 _x37 h1 _x4 _x3 _x1
theorem c4522 (_x8 : p false 1 3) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x11 : ¬ p false 1 6) (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 _x17 _x14 _x7 t
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p false 0 6 := fun t => c266 h t _x1 _x7 _x14 _x17 h3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c497 h h5 _x26 t _x34 h1 h2
  have h7 : ¬ p false 5 6 := fun t => c268 h _x3 _x1 _x7 _x14 t h3
  have h8 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 _x14 _x17 t
  have h9 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 _x8 _x17 _x14 t
  have h10 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 _x14 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c1815 h h0 h9 h8 h10 h4 _x11 t h7)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : ¬ p false 1 5 := fun t => c288 h _x3 _x1 t _x14 h11 h3
  have h14 : ¬ p true 1 3 := fun t => c621 h h5 _x26 h12 _x37 t h2
  have h15 : ¬ p true 1 2 := fun t => c501 h h5 _x26 h12 _x34 t h2
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c1449 h _x23 h15 h6 t _x24 h14 _x38 _x39)
  exact c493 h h5 _x26 h16 h1 _x34 h17
theorem c4523 (_x41 : p true 4 6) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c4511 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 h1 h0 _x7 t
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c4513 h t _x41 h3 _x7 h1 h4 h0 _x34 _x37 h6 _x4 _x2 _x1
  have h8 : ¬ p true 3 6 := fun t => c4521 h t _x41 _x7 _x34 _x37 _x4 _x3 _x2 _x1
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h9 h1 h0
  have h11 : ¬ p false 0 6 := fun t => c266 h t _x1 _x7 h0 h1 h9
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h14 : ¬ p true 0 2 := fun t => c445 h h6 t _x34 h3 h12 h4
  have h15 : ¬ p true 0 3 := fun t => c565 h h6 t _x37 h3 h12 h4
  have h16 : ¬ p true 2 5 := fun t => c497 h h13 h6 t _x34 h3 h12
  have h17 : ¬ p false 1 3 := fun t => c4522 h t h15 h14 h10 h8 h7 _x7 h1 h0 _x34 _x37 h6 _x4 _x3 _x1
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c505 h h6 t h18 _x37 _x41 h4
  have h20 : ¬ p true 0 4 := fun t => c597 h h6 t _x37 h18 h12 h4
  have h21 : ¬ p true 4 5 := fun t => c621 h h13 h6 t _x37 h18 h12
  have h22 : ¬ p true 1 5 := fun t => c611 h h13 h6 t h18 _x37 _x41
  exact c1111 h h19 h14 h15 h20 h22 h16 h7 h21
theorem c4524 (_x8 : p false 1 3) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 _x14 _x17 t
  have h1 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 _x17 _x14 _x7 t
  have h2 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 _x8 _x17 _x14 t
  have h3 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 _x7 _x14 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c4516 h _x18 _x8 t _x7 _x17 _x14 _x4 _x3 _x2 _x1)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c1813 h h1 h2 h0 h3 t _x15 _x18 _x21)
  exact c364 h h5 _x3 _x17 _x14 _x7 h4
theorem c4525 (_x7 : p false 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c4511 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 h0 h2 _x7 t
  have h6 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h2 h0 t
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : ¬ p true 4 6 := fun t => c4523 h t _x7 _x34 _x37 _x4 _x3 _x2 _x1
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 h0 h2 t h9
  have h11 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h2 h0 t h9
  have h12 : ¬ p false 5 6 := fun t => c388 h _x4 _x1 _x7 h2 t h9
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h15 : ¬ p true 0 3 := fun t => c685 h h4 t _x37 _x34 h13 h1
  have h16 : ¬ p true 0 1 := fun t => c397 h h4 t h7 _x34 h13 h1
  have h17 : ¬ p true 0 2 := fun t => c637 h h4 t _x34 _x37 h14 h1
  have h18 : ¬ p false 1 3 := fun t => c4524 h t h12 h11 h10 _x7 h0 h2 _x4 _x3 _x2 _x1
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c8 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c825 h h7 h19 h14 h1 t _x34
  have h21 : ¬ p true 3 5 := fun t => c817 h h7 h19 t h1 h13 _x34
  have h22 : ¬ p true 0 4 := fun t => c589 h h4 t h7 h19 h14 h1
  have h23 : ¬ p true 1 5 := fun t => c805 h t h19 _x37 _x34 h13 h1
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c1111 h h16 h17 h15 h22 h23 h20 h21 t)
  have h26 : ¬ p false 2 4 := fun t => c126 h _x4 _x3 h0 h24 _x7 t
  have h27 : ¬ p false 1 6 := fun t => c452 h _x4 _x2 h2 h24 t h9
  have h28 : ¬ p true 2 3 := fun t => c801 h h7 h19 t h13 h1 h25
  have h29 : p false 4 5 := Classical.byContradiction (fun t => c1812 h h5 h26 h6 t h27 h10 h11 h12)
  have h30 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h28)
  exact c24 h _x4 _x1 _x7 h30 h0 h29
theorem c4526 (_x11 : p false 1 6) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x8 : p false 1 3) (_x22 : ¬ p true 0 1) (_x28 : p true 1 2) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 5 := fun t => c775 h _x30 _x28 t _x42 _x39 _x37
  have h1 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 _x39 _x42
  have h2 : ¬ p false 2 6 := fun t => c300 h _x3 _x1 _x11 t _x14 _x17
  have h3 : ¬ p false 0 6 := fun t => c334 h t _x2 _x14 _x17 _x8 _x11
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h6 : ¬ p true 0 3 := fun t => c685 h _x26 t _x37 _x34 h4 _x42
  have h7 : ¬ p true 3 5 := fun t => c787 h _x30 _x28 h4 _x42 t _x37
  have h8 : ¬ p true 0 4 := fun t => c469 h _x26 t _x30 _x28 h4 _x42
  have h9 : ¬ p true 4 5 := fun t => c499 h h5 _x26 t _x30 _x28 h4
  exact c1111 h _x22 _x23 h6 h8 h1 h0 h7 h9
theorem c4527 (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c4511 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h0 h1 _x8 t
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 _x8 h1 h0 t
  have h5 : ¬ p false 1 2 := fun t => c4525 h t _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c757 h t h6 _x34 _x37 _x39 h7
  have h11 : ¬ p true 2 5 := fun t => c775 h h3 h6 t h7 _x39 _x37
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h13 : ¬ p false 3 4 := fun t => c98 h _x4 _x2 h0 h12 _x8 t
  have h14 : ¬ p false 1 6 := fun t => c4526 h t _x39 _x23 h3 _x8 _x22 h6 h1 h7 h0 _x34 _x37 h9 _x3 _x2 _x1
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c755 h h15 h6 _x34 _x37 t h7
  have h17 : ¬ p true 0 3 := fun t => c565 h h9 t _x37 h3 h15 h7
  have h18 : ¬ p true 0 4 := fun t => c477 h h9 t _x34 h6 h15 h7
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c1111 h _x22 _x23 h17 h18 h10 h11 h16 t)
  have h20 : ¬ p true 0 6 := fun t => c501 h t h9 h19 _x34 h6 h15
  have h21 : ¬ p true 2 3 := fun t => c753 h h3 h6 t _x39 h7 h19
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : ¬ p false 3 6 := fun t => c330 h h22 _x2 h0 h12 _x8 t
  have h25 : ¬ p false 2 6 := fun t => c278 h h22 _x1 _x8 h1 h0 t
  exact c2077 h _x2 h25 h14 h2 h4 h23 h24 h22 h12 h13 _x8 _x4
theorem c4528 (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x8 : p false 1 3) (_x22 : ¬ p true 0 1) (_x28 : p true 1 2) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : ¬ p false 0 6 := fun t => c330 h t _x2 _x14 h0 _x8 _x18
  have h2 : ¬ p false 2 6 := fun t => c288 h _x3 _x1 h0 _x14 t _x18
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h5 : ¬ p true 2 5 := fun t => c497 h h3 _x26 t _x34 _x30 _x32
  have h6 : ¬ p true 4 5 := fun t => c499 h h3 _x26 t _x30 _x28 h4
  exact c1111 h _x22 _x23 _x24 _x25 _x31 h5 _x38 h6
theorem c4529 (_x8 : p false 1 3) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 2 := fun t => c4525 h t _x34 _x37 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c385 h h4 t h2 _x34 _x41 h0
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c4511 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h7 h6 _x8 t
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c433 h h4 t h2 h9 _x41 h0
  have h11 : ¬ p true 3 6 := fun t => c4527 h t h10 _x8 h5 _x34 _x37 _x4 _x3 _x2 _x1
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h12 h6 h7
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c755 h h14 h2 _x34 _x37 t h0
  have h16 : ¬ p true 0 3 := fun t => c565 h h4 t _x37 h9 h14 h0
  have h17 : ¬ p true 0 4 := fun t => c477 h h4 t _x34 h2 h14 h0
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c4528 h t h17 h16 h15 h14 h12 h10 h9 _x8 h5 h2 h7 _x34 h4 _x3 _x2 _x1)
  have h19 : ¬ p true 0 6 := fun t => c491 h t h4 h18 h2 _x34 _x41
  have h20 : p true 1 3 := Classical.byContradiction (fun t => c4409 h h18 h14 t h2 h15 h0 _x41 _x34 _x37 h4)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h22 : ¬ p true 2 6 := fun t => c805 h h18 h20 _x37 _x34 t h0
  have h23 : ¬ p false 2 6 := fun t => c278 h h21 _x1 _x8 h6 h7 t
  exact c15 h h23 h22
theorem c4530 (_x39 : p true 3 6) (_x29 : p true 1 3) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c765 h _x29 _x28 _x34 _x41 _x42 t
  have h1 : ¬ p true 2 5 := fun t => c777 h _x29 _x28 t _x42 _x41 _x37
  have h2 : ¬ p true 0 1 := fun t => c385 h _x26 t _x28 _x34 _x41 _x42
  have h3 : ¬ p true 0 2 := fun t => c637 h _x26 t _x34 _x37 _x39 _x42
  have h4 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 _x39 _x42
  have h5 : ¬ p true 4 5 := fun t => c761 h _x29 _x28 _x34 t _x42 _x39
  have h6 : ¬ p true 0 6 := fun t => c4325 h _x28 _x39 h5 _x29 _x34 _x37 _x41 h0 _x42 t
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c1101 h h2 h3 t h6 h4 h1 h0 h5)
  have h8 : ¬ p true 1 6 := fun t => c3906 h h3 h6 h2 h4 h5 _x34 _x39 h0 t h1 _x28
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c1106 h h2 h3 t h6 h4 h1 h0 h5)
  have h10 : ¬ p true 2 3 := fun t => c709 h _x26 h7 _x34 t _x39 _x42
  have h11 : ¬ p true 1 4 := fun t => c589 h _x26 h7 t _x29 _x39 _x42
  have h12 : ¬ p true 2 6 := fun t => c685 h _x26 h9 _x37 _x34 t _x42
  exact c2156 h h10 h8 h4 h9 h2 h7 h3 h11 h12 _x39 _x42
theorem c4531 (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c245 h _x27 t _x37 _x34 _x28 _x32
  have h1 : ¬ p true 0 2 := fun t => c191 h _x27 t _x28 _x29 _x37 _x41
  have h2 : ¬ p true 1 5 := fun t => c611 h _x27 _x26 t _x29 _x37 _x41
  have h3 : ¬ p true 4 5 := fun t => c501 h _x27 _x26 t _x34 _x28 _x32
  exact c1111 h _x22 h1 h0 _x25 h2 _x35 _x38 h3
theorem c4532 (_x41 : p true 4 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4525 h t _x34 _x37 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c4511 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c385 h h6 t h1 _x34 _x41 h3
  have h8 : ¬ p false 1 3 := fun t => c4529 h t _x41 _x34 _x37 _x4 _x3 _x2 _x1
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c777 h h9 h1 t h3 _x41 _x37
  have h11 : ¬ p true 3 5 := fun t => c765 h h9 h1 _x34 _x41 h3 t
  have h12 : ¬ p true 3 6 := fun t => c4530 h t h9 _x41 h1 h3 _x34 _x37 h6
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h13 h2 h4
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c477 h h6 t _x34 h1 h15 h3
  have h17 : ¬ p true 0 6 := fun t => c4531 h t h16 h15 h11 h10 h9 h7 _x41 h1 _x34 _x37 h6
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c3894 h t h11 h14 _x41 h10 h0 h18 _x4 _x3 _x2 _x1
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c433 h h6 t h1 h20 _x41 h3
  have h22 : ¬ p true 0 3 := fun t => c553 h h6 t h9 h20 _x41 h3
  have h23 : ¬ p true 4 5 := fun t => c3931 h t h12 h20 h11 h14 _x41 h3 h4 h0 h18 _x4 _x2 _x1
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c1091 h h21 h22 h16 h17 t h10 h11 h23)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h26 : ¬ p true 2 3 := fun t => c745 h h24 h1 t _x37 _x41 h3
  have h27 : ¬ p false 2 3 := fun t => c722 h h18 _x4 h25 h4 t h13
  exact c12 h h27 h26
theorem c4533 (_x8 : p false 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4484 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 0 5 := fun t => c4352 h t _x4 _x1 _x2 _x3
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c4511 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4458 h t _x34 _x37 _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 4 6 := fun t => c4532 h t _x34 _x37 _x4 _x3 _x2 _x1
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h4 h3 t h6
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c637 h h2 t _x34 _x37 h8 h0
  have h10 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 h3 h4 t h6
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h4 h3 _x8 t
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c4527 h h8 h9 _x8 t _x34 _x37 _x4 _x3 _x2 _x1)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  exact c397 h h2 h13 h14 _x34 h11 h0
end A5.SevenCert
