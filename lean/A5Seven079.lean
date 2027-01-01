import A5Seven078
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c17080 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t h0 _x8 _x18
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 h0 _x15
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 3 := fun t => c61 h t _x22 h1 h6 h3 h5
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c228 h _x4 h8 _x8 h0 _x15 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c407 h t _x22 h1 h6 h3 h10
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c16416 h _x18 h9 h11 _x10 t _x15 _x14 _x4 _x22)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h12
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h11 h12)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  exact c378 h _x6 h15 h14 _x8 h0 _x15
theorem c17081 (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c17079 h t _x18 _x4 _x8 _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c17080 h t _x10 h1 _x18 h3 _x4 _x8 h2)
  have h5 : ¬ p false 0 5 := fun t => c374 h h1 t h4 h0 _x8 _x18
  have h6 : ¬ p false 2 4 := fun t => c254 h h1 _x4 t h0 _x8 _x18
  have h7 : ¬ p false 3 4 := fun t => c258 h h1 _x4 t _x8 h0 h3
  have h8 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h3 _x20
  have h9 : ¬ p false 0 2 := fun t => c192 h _x4 t h0 _x8 _x18 _x20
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c16634 h _x18 _x20 h1 t _x8 _x10 h4 _x4 h2)
  have h11 : ¬ p false 4 5 := fun t => c772 h _x8 h0 h4 t _x20 _x18
  have h12 : ¬ p false 1 4 := fun t => c812 h t _x8 h10 h4 h3 _x20
  exact c1036 h _x1 h9 h8 h5 h12 h6 h7 h11
theorem c17082 (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c1764 h _x9 _x13 _x16 _x20 _x5 _x10 t _x21)
  have h10 : ¬ p true 2 6 := fun t => c415 h h6 h7 h3 h8 t h4
  exact c16587 h _x2 h4 h10 h0 h1 h5 _x6 h9 h2 h3 _x14 _x4 h7
theorem c17083 (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c17081 h t _x10 _x18 _x4 _x8 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c17079 h t _x18 _x4 _x8 _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c17080 h t _x10 h3 _x18 h5 _x4 _x8 h4)
  have h7 : ¬ p false 0 5 := fun t => c374 h h3 t h6 h0 _x8 _x18
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p false 2 4 := fun t => c254 h h3 _x4 t h0 _x8 _x18
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c258 h h3 _x4 t _x8 h0 h5
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h15 : ¬ p false 1 4 := fun t => c222 h _x4 _x2 h5 _x18 _x8 t
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c17082 h t h15 _x2 h1 h7 h6 _x10 h10 h12 h3 _x4 _x1)
  have h18 : ¬ p false 0 3 := fun t => c346 h h3 t _x8 h0 h6 h17
  have h19 : ¬ p false 3 5 := fun t => c310 h h3 _x2 h0 _x8 t h17
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h22 : ¬ p true 1 2 := fun t => c127 h h14 h20 h21 h9 t h11
  have h23 : ¬ p true 2 5 := fun t => c61 h h20 h4 h9 t h11 h13
  have h24 : ¬ p true 0 2 := fun t => c93 h h20 t h11 h16 h9 h21
  have h25 : ¬ p true 5 6 := fun t => c537 h h20 h4 h9 t h2 h13
  have h26 : ¬ p true 1 6 := fun t => c569 h h8 h20 h13 h2 t h9
  have h27 : ¬ p true 2 3 := fun t => c119 h h8 h20 t h11 h16 h9
  have h28 : ¬ p true 0 6 := fun t => c527 h t h4 h9 h21 h13 h2
  exact c7292 h h28 h27 h8 h26 h20 h25 h9 h23 h24 h22 h16
theorem c17084 (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c17079 h t _x18 _x4 _x8 _x1)
  have h2 : ¬ p false 2 4 := fun t => c254 h h1 _x4 t h0 _x8 _x18
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : ¬ p false 3 4 := fun t => c258 h h1 _x4 t _x8 h0 h4
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c17080 h t _x10 h1 _x18 h4 _x4 _x8 h7)
  have h10 : ¬ p false 0 5 := fun t => c374 h h1 t h9 h0 _x8 _x18
  have h11 : ¬ p false 4 6 := fun t => c17081 h t _x10 _x18 _x4 _x8 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p false 0 2 := fun t => c17083 h t _x10 _x18 _x4 _x8 _x1
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c65 h h14 h7 h8 t h6 h3
  have h16 : ¬ p true 5 6 := fun t => c417 h h14 h7 h8 t h12 h3
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 1 4 := fun t => c16590 h t h12 h6 h1 h17 h8 h9 _x4 h7
  have h20 : ¬ p false 0 3 := fun t => c346 h h1 t _x8 h0 h9 h18
  exact c1035 h _x1 h13 h20 h10 h19 h2 h5 h11
theorem c17085 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c17079 h t _x18 _x4 _x8 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c17084 h t _x18 _x4 _x8 _x1)
  have h4 : ¬ p false 4 5 := fun t => c602 h h2 _x4 t h3 _x8 _x18
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h6 : ¬ p false 3 4 := fun t => c258 h h2 _x4 t _x8 h0 h5
  have h7 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 h5 h0 h3
  have h8 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h5 _x20
  have h9 : ¬ p true 0 6 := fun t => c17073 h _x20 _x14 h3 t _x18 h5 _x4 _x1
  have h10 : ¬ p true 1 3 := fun t => c11931 h h8 h9 t
  exact c16478 h _x18 h7 h8 _x20 h4 h6 h9 h3 h10 h1 _x4 _x1
theorem c17086 (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c17079 h t _x18 _x4 _x8 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c17084 h t _x18 _x4 _x8 _x1)
  have h3 : ¬ p false 4 5 := fun t => c602 h h1 _x4 t h2 _x8 _x18
  have h4 : ¬ p false 2 4 := fun t => c254 h h1 _x4 t h0 _x8 _x18
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h7 : ¬ p false 3 4 := fun t => c258 h h1 _x4 t _x8 h0 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 4 6 := fun t => c17085 h t _x14 _x18 _x4 _x8 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c16484 h t h11 h1 h2 _x8 h6 _x14 _x4 _x1
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p false 0 3 := fun t => c16485 h t h4 _x18 h13 h11 h7 h1 h2 h6 _x14 _x4 h9
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c49 h h16 h9 t h5 h10 h14
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c252 h h1 _x4 h18 _x8 t h6
  have h20 : ¬ p false 0 2 := fun t => c222 h _x4 t h6 _x18 _x8 h18
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c1032 h _x1 h20 h15 t h4 h7 h3 h11)
  have h23 : ¬ p true 5 6 := fun t => c677 h h8 h16 h21 h10 t h12
  have h24 : ¬ p false 5 6 := fun t => c588 h h22 _x4 h18 _x8 _x18 t
  exact c21 h h24 h23
theorem c17087 (_x18 : p false 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c17079 h t _x18 _x4 _x8 _x1)
  have h3 : ¬ p false 3 4 := fun t => c258 h h2 _x4 t _x8 h0 h1
  have h4 : ¬ p false 2 4 := fun t => c254 h h2 _x4 t h0 _x8 _x18
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c17084 h t _x18 _x4 _x8 _x1)
  have h6 : ¬ p false 4 5 := fun t => c602 h h2 _x4 t h5 _x8 _x18
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c17086 h t _x18 _x4 _x8 _x1)
  have h8 : ¬ p false 0 5 := fun t => c374 h h2 t h7 h0 _x8 _x18
  have h9 : ¬ p false 0 2 := fun t => c330 h h2 t h7 h5 _x8 _x18
  have h10 : ¬ p false 1 4 := fun t => c470 h h2 _x4 t h5 h7 h1
  have h11 : ¬ p false 0 3 := fun t => c350 h h2 t _x8 h5 h7 h1
  exact c1036 h _x1 h9 h11 h8 h10 h4 h3 h6
theorem c17088 (_x32 : p true 1 6) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h4 _x20
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c289 h h6 h3 _x31 _x35 t h2
  have h8 : ¬ p true 2 3 := fun t => c287 h _x27 h3 _x31 _x35 t h2
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p true 4 5 := fun t => c581 h h9 h6 h2 _x32 _x31 t
  have h11 : ¬ p true 0 2 := fun t => c333 h h6 t _x35 _x31 _x32 h2
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : ¬ p false 3 5 := fun t => c784 h _x8 h0 h4 _x20 h12 t
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 1 2 := fun t => c365 h _x27 h6 h14 _x35 t _x32
  have h16 : ¬ p true 1 4 := fun t => c591 h _x27 h9 t _x31 h14 h2
  have h17 : ¬ p true 4 6 := fun t => c529 h h9 h3 _x31 h14 h2 t
  have h18 : ¬ p true 3 4 := fun t => c599 h _x27 h9 t h14 _x31 _x32
  exact c1502 h h11 h15 h8 h7 h16 h18 h10 h17
theorem c17089 (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x32 : ¬ p true 1 6) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x39 : p true 3 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 1 3 := fun t => c331 h h2 h3 h1 h0 t _x39
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 2 6 := fun t => c289 h h6 h5 h0 h1 t _x39
  have h8 : ¬ p false 3 5 := fun t => c16385 h _x39 _x2 _x32 _x19 t h7 _x3 h2 _x10 h4 _x15 _x14 _x4 _x1
  exact c1081 h _x1 _x2 _x3 _x6 _x10 _x14 h8 _x19
theorem c17090 (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 2 3 := fun t => c287 h h6 h1 h3 h2 t h5
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h11 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h9 _x20
  have h12 : ¬ p true 1 6 := fun t => c17088 h t _x20 h6 h2 h3 _x4 _x8 _x1
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c204 h _x4 t h8 _x8 h13 _x20
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c17089 h t h14 h12 h11 _x6 _x14 _x10 h5 h9 _x4 _x1)
  have h16 : ¬ p false 3 5 := fun t => c784 h _x8 h0 h9 _x20 h15 t
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h18 : ¬ p false 2 4 := fun t => c16375 h h8 t h16 h13 h14 h11 _x10 _x8 _x14 _x4 _x1
  have h19 : ¬ p true 2 4 := fun t => c711 h h6 h10 t h2 h17 h5
  exact c13 h h18 h19
theorem c17091 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 2 4 := fun t => c407 h h1 _x22 h3 h2 t h4
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 0 5 := fun t => c134 h t _x4 h6 h0 _x8 _x17
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h9 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 _x8 _x17 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c1879 h h7 _x10 _x14 h9 _x6 t _x18 _x20)
  have h12 : ¬ p true 3 4 := fun t => c531 h h1 _x22 h3 h10 t h8
  have h13 : ¬ p false 3 4 := fun t => c218 h _x4 _x2 _x15 h11 _x8 t
  exact c16 h h13 h12
theorem c17092 (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 4 6 := fun t => c17090 h t _x6 _x14 _x10 _x4 _x8 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c407 h h7 h6 h1 h0 t h9
  have h11 : ¬ p true 2 6 := fun t => c409 h h5 h6 h1 h0 t h9
  have h12 : ¬ p true 3 5 := fun t => c529 h h5 h6 h1 t h3 h9
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : ¬ p true 1 3 := fun t => c16503 h h14 h8 h7 _x10 t h4 h0 _x4 _x1
  have h16 : ¬ p false 0 2 := fun t => c17091 h t h14 h8 _x6 _x14 _x10 h2 h4 _x4 _x8 h6
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c453 h h5 h17 h0 h1 t h9
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 4 5 := fun t => c814 h h19 _x8 h14 t h13 h4
  have h21 : ¬ p false 0 3 := fun t => c232 h _x4 t _x8 h19 h4 h13
  exact c16385 h h3 h16 h18 h20 h14 h11 h21 h7 _x10 h15 h4 _x14 _x4 _x1
theorem c17093 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c17092 h t _x14 _x10 _x4 _x8 _x1)
  have h7 : ¬ p false 3 4 := fun t => c258 h h6 _x4 t _x8 h0 h5
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c59 h h3 h4 h1 h2 t h8
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h5 _x20
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c61 h h12 h4 h1 h2 t h8
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 3 5 := fun t => c16410 h t h14 _x20 h6 _x8 h5 _x14 _x4 h4
  have h16 : ¬ p false 1 6 := fun t => c256 h h6 _x4 h14 h10 _x8 t
  exact c16411 h h16 h15 h11 h6 _x10 _x8 h5 h2 _x4 _x1
theorem c17094 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c17092 h t _x14 _x10 _x4 _x8 _x1)
  have h9 : ¬ p false 3 4 := fun t => c258 h h8 _x4 t _x8 h0 h4
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c535 h h5 h6 h1 t h3 h10
  have h12 : ¬ p true 2 3 := fun t => c59 h h5 h6 h1 h7 t h10
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p false 1 4 := fun t => c252 h h8 _x4 t _x8 h14 h4
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p false 4 6 := fun t => c17093 h t _x14 _x10 _x4 _x8 _x1
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c529 h h5 h6 h1 t h3 h18
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : ¬ p false 0 5 := fun t => c378 h h8 t h20 _x8 h0 h4
  have h22 : ¬ p false 2 4 := fun t => c706 h h8 _x4 t h14 h20 h13
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h21 t)
  have h24 : ¬ p true 1 3 := fun t => c10284 h h23 t
  have h25 : ¬ p true 0 6 := fun t => c613 h t h23 h1 h16 h10 h3
  exact c16415 h h20 h15 h22 h17 h9 h25 _x10 h24 h4 _x14 h6
theorem c17095 (_x16 : p false 3 4) (_x2 : p false 0 2) (_x29 : ¬ p true 1 3) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c17094 h t _x10 _x4 _x8 _x1)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h8 : ¬ p false 3 5 := fun t => c16579 h _x20 h2 _x27 h7 t _x8 h3 h6 _x4 h5
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c591 h _x27 h4 t h3 h9 h2
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p true 4 6 := fun t => c529 h h4 h5 h3 h9 h2 t
  have h13 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h7 _x20
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p false 5 6 := fun t => c776 h _x8 h0 h6 t _x20 _x16
  have h16 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 h7 t _x8 _x16
  have h17 : ¬ p true 2 6 := fun t => c16882 h _x27 h6 _x2 _x29 _x16 h11 h3 t _x4 _x8 _x1
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h20 : ¬ p true 3 4 := fun t => c535 h h4 h5 h3 h18 h2 t
  have h21 : ¬ p true 4 5 := fun t => c581 h h4 h14 h2 h19 h3 t
  have h22 : ¬ p true 2 5 := fun t => c17088 h h19 _x20 _x27 t h3 _x4 _x8 _x1
  have h23 : ¬ p true 0 2 := fun t => c13180 h h22 h2 h3 h5 h17 t h12 h14 h4 h18 h21
  have h24 : p true 1 2 := Classical.byContradiction (fun t => c1497 h h23 t h22 h17 h10 h20 h21 h12)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c1492 h h23 t h22 h17 h10 h20 h21 h12)
  exact c355 h _x27 h14 h25 h24 h3 h18
theorem c17096 (_x2 : p false 0 2) (_x29 : ¬ p true 1 3) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c17094 h t _x10 _x4 _x8 _x1)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h7 : ¬ p false 3 5 := fun t => c16579 h _x20 h1 _x27 h6 t _x8 h2 h5 _x4 h4
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c591 h _x27 h3 t h2 h8 h1
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c17095 h t _x2 _x29 _x20 _x27 _x10 _x4 _x8 _x1
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c535 h h3 h4 h2 t h1 h12
  have h14 : ¬ p true 1 6 := fun t => c599 h _x27 h3 h12 h8 h2 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  exact c456 h _x4 _x2 h5 h15 h16 h10
theorem c17097 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17094 h t _x10 _x4 _x8 _x1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p false 3 5 := fun t => c16579 h _x20 h7 h5 h3 t _x8 h4 h2 _x4 h1
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c6727 h h8 _x6 t
  have h11 : ¬ p false 0 2 := fun t => c17096 h t h10 _x20 h5 _x10 _x4 _x8 _x1
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 2 6 := fun t => c293 h h12 h1 h4 h9 h7 t
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h15 : ¬ p true 4 6 := fun t => c529 h h14 h1 h4 h9 h7 t
  have h16 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h3 _x20
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p false 5 6 := fun t => c776 h _x8 h0 h2 t _x20 _x16
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1078 h _x1 h11 h16 _x6 _x10 h8 t h18)
  have h21 : ¬ p true 2 5 := fun t => c16618 h t h12 h20 h7 _x20 h5 h9 _x8 h4 h2 h1
  have h22 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 h20 h2 h3
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c13180 h h21 h7 h4 h1 h13 h12 h15 h17 h14 h19 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  exact c581 h h14 h17 h7 h24 h4 h23
theorem c17098 (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17094 h t _x10 _x4 _x8 _x1)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 3 5 := fun t => c16579 h _x20 h5 h1 h6 t _x8 h3 h2 _x4 h8
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c6727 h h9 _x6 t
  have h12 : ¬ p true 1 4 := fun t => c591 h h1 h7 t h3 h10 h5
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c17096 h t h11 _x20 h1 _x10 _x4 _x8 _x1
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c17097 h t _x20 _x6 _x10 _x4 _x8 _x1
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c535 h h7 h8 h3 t h5 h17
  have h19 : ¬ p true 4 5 := fun t => c531 h h1 h8 h3 t h17 h5
  have h20 : ¬ p true 1 6 := fun t => c599 h h1 h7 h17 h10 h3 t
  have h21 : ¬ p true 2 4 := fun t => c65 h h15 h8 h3 h10 h17 t
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h26 : ¬ p false 0 5 := fun t => c468 h t _x4 h13 h0 h6 h22
  exact c17026 h _x20 h26 h25 h14 h24 h16 h4 _x6 h23 h2 _x8 _x1
theorem c17099 (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : ¬ p false 4 6 := fun t => c17098 h t _x6 _x10 _x4 _x8 _x1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c529 h h5 h1 h4 t h3 h7
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c17094 h t _x10 _x4 _x8 _x1)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h13 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h11 h9 _x8 t
  have h14 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 _x8 h9 t
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : ¬ p true 3 4 := fun t => c531 h h10 h1 h4 h16 t h3
  have h18 : ¬ p true 1 3 := fun t => c603 h h10 h5 h16 h4 t h3
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : ¬ p true 0 5 := fun t => c16580 h _x2 h15 t h16 h7 h3 h10 h12 h9 h18 h4 _x4 h1
  have h21 : ¬ p false 0 5 := fun t => c138 h t _x4 h19 _x8 h0 h11
  exact c5 h h21 h20
theorem c17100 (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : ¬ p true 3 5 := fun t => c529 h h5 h4 _x31 t _x39 h6
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 3 4 := fun t => c531 h h9 h4 _x31 h10 t _x39
  have h12 : ¬ p true 0 3 := fun t => c533 h t h4 _x31 h10 h6 _x39
  have h13 : ¬ p true 1 2 := fun t => c435 h h9 h3 t _x31 h10 h6
  have h14 : ¬ p true 2 6 := fun t => c413 h h3 h4 _x31 h10 h6 t
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h16 : ¬ p false 1 4 := fun t => c128 h _x4 h15 h8 _x14 h0 t
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c1024 h _x1 _x2 _x5 _x6 h16 t _x19 _x20)
  have h19 : ¬ p true 2 5 := fun t => c451 h h9 h3 t _x31 h17 h6
  have h20 : ¬ p false 5 6 := fun t => c696 h _x4 h15 h8 t _x15 h18
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c16560 h t h13 h4 h19 h17 h11 h14 h10 h6 h9 h2 _x31)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  exact c443 h h9 h3 h21 h17 _x31 h22
theorem c17101 (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c17099 h t _x6 _x10 _x4 _x8 _x1
  have h2 : ¬ p false 4 6 := fun t => c17098 h t _x6 _x10 _x4 _x8 _x1
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c17094 h t _x10 _x4 _x8 _x1)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h8 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h3
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c17100 h t h8 h1 h2 _x6 h3 h4 h6 h7 _x4 _x1)
  have h10 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 h9 h3 h7
  have h11 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h3 h9
  have h12 : ¬ p false 5 6 := fun t => c788 h _x8 h0 h7 t h9 _x16
  exact c1128 h _x1 h1 h11 h8 h10 h5 h2 h12
theorem c17102 (_x32 : p true 1 6) (_x24 : p true 0 3) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x41 : p true 4 6) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 4 := fun t => c185 h _x23 _x22 _x32 _x39 _x37 t
  have h2 : ¬ p true 0 5 := fun t => c569 h t _x24 _x37 _x41 _x32 _x31
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  exact c134 h h4 _x4 h3 h0 _x8 _x17
theorem c17103 (_x6 : ¬ p false 0 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17094 h t _x10 _x4 _x8 _x1)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p false 4 6 := fun t => c17098 h t _x6 _x10 _x4 _x8 _x1
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c529 h h6 h7 h2 t h4 h10
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c17099 h t _x6 _x10 _x4 _x8 _x1
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p false 3 4 := fun t => c17101 h t _x6 _x10 _x4 _x8 _x1
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c535 h h6 h7 h2 t h4 h16
  have h18 : ¬ p true 4 5 := fun t => c531 h h8 h7 h2 t h16 h4
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h1 h19
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c17102 h t h21 h16 h14 h12 h10 h2 h4 _x4 _x8 h7
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : ¬ p false 2 4 := fun t => c814 h h23 _x8 h12 h19 t h5
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c1030 h _x1 h13 h20 _x6 t h24 h15 h9)
  have h27 : ¬ p true 1 3 := fun t => c165 h h14 h7 t h4 h10 h25
  have h28 : ¬ p false 0 5 := fun t => c16750 h h26 t h5 h10 _x8 h12 h1 _x4 h7
  have h29 : ¬ p true 0 5 := fun t => c16583 h t h17 h11 h16 h21 h18 h9 h4 h8 h5 h27 h2 _x4
  exact c5 h h28 h29
theorem c17104 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c17103 h t _x10 _x4 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17094 h t _x10 _x4 _x8 _x1)
  have h3 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h9 : ¬ p false 3 4 := fun t => c258 h h1 _x4 t _x8 h0 h8
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c535 h h7 h5 h6 t h4 h10
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c466 h h1 _x4 t h0 h2 h12
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p false 0 3 := fun t => c346 h h1 t _x8 h0 h2 h12
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p false 3 5 := fun t => c310 h h1 _x2 h0 _x8 t h12
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1218 h _x1 h13 _x10 t h15 h9 h17 h3)
  have h20 : ¬ p true 0 6 := fun t => c591 h t h7 h14 h6 h18 h4
  have h21 : ¬ p true 4 6 := fun t => c529 h h7 h5 h6 h18 h4 t
  have h22 : ¬ p false 4 5 := fun t => c484 h h1 _x4 t h2 h0 h19
  have h23 : ¬ p false 2 3 := fun t => c204 h _x4 _x2 t _x8 h19 _x20
  have h24 : ¬ p false 0 5 := fun t => c486 h t _x4 _x20 h19 h0 h2
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h27 : p true 0 5 := Classical.byContradiction (fun t => c5 h h24 t)
  have h28 : ¬ p true 1 6 := fun t => c581 h h7 h16 h4 t h6 h25
  have h29 : ¬ p true 2 4 := fun t => c63 h h7 h5 h6 h18 h26 t
  have h30 : ¬ p true 0 2 := fun t => c87 h h27 t h26 h10 h14 h6
  have h31 : ¬ p true 1 2 := fun t => c141 h h27 h7 h10 h26 t h6
  exact c16640 h h14 h31 h29 h26 h27 h28 h21 h10 h30 h4 h20 h5
theorem c17105 (_x17 : p false 3 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c378 h _x6 t _x17 _x8 h0 _x15
  have h2 : ¬ p false 4 5 := fun t => c784 h _x8 h0 _x15 _x20 t _x17
  have h3 : ¬ p false 2 4 := fun t => c764 h _x8 h0 t _x20 _x21 _x17
  exact c1036 h _x1 _x2 _x3 h1 _x9 h3 _x16 h2
theorem c17106 (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c17103 h t _x10 _x4 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17094 h t _x10 _x4 _x8 _x1)
  have h3 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h9 : ¬ p false 3 4 := fun t => c258 h h1 _x4 t _x8 h0 h8
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c535 h h7 h5 h6 t h4 h10
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c466 h h1 _x4 t h0 h2 h12
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p false 0 3 := fun t => c346 h h1 t _x8 h0 h2 h12
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p false 0 2 := fun t => c17104 h t _x20 _x10 _x4 _x8 _x1
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p false 3 5 := fun t => c17105 h t h17 _x20 h13 h15 h12 h9 h1 h8 _x8 _x1
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1218 h _x1 h13 _x10 t h15 h9 h19 h3)
  have h22 : ¬ p true 2 4 := fun t => c93 h h16 h18 t h14 h6 h20
  have h23 : ¬ p true 2 3 := fun t => c89 h h7 h18 t h20 h6 h14
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  exact c256 h h1 _x4 h24 h25 _x8 h21
theorem c17107 (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c17094 h t _x10 _x4 _x8 _x1)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c17103 h t _x10 _x4 _x8 _x1)
  have h9 : ¬ p false 3 4 := fun t => c258 h h8 _x4 t _x8 h0 h3
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c535 h h4 h5 h6 t h2 h10
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c346 h h8 t _x8 h0 h7 h12
  have h14 : ¬ p false 1 4 := fun t => c466 h h8 _x4 t h0 h7 h12
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : ¬ p false 4 6 := fun t => c17106 h t _x10 _x4 _x8 _x1
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c529 h h4 h5 h6 t h2 h18
  have h20 : ¬ p true 0 5 := fun t => c583 h t h15 h2 h18 h16 h6
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  exact c378 h h8 h22 h21 _x8 h0 h3
theorem c17108 (_x32 : p true 1 6) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h3 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 h2 h0 h1
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 4 5 := fun t => c541 h h7 h8 _x32 h6 _x38 t
  have h10 : ¬ p true 2 3 := fun t => c303 h h4 h8 _x32 h6 t _x35
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  exact c798 h h1 _x8 h12 h2 _x20 h11
theorem c17109 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 h2 h0 h3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c10284 h h6 t
  have h8 : ¬ p false 3 5 := fun t => c16426 h t _x20 h4 h3 h7 h2 _x14 _x4 _x1
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c17108 h t h9 _x20 h1 _x4 _x8 _x1
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h15 : ¬ p true 2 4 := fun t => c711 h h4 h14 t h1 h9 h13
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h18 : ¬ p true 1 2 := fun t => c267 h h4 h17 t h1 h9 h13
  have h19 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h2 _x20
  have h20 : ¬ p false 5 6 := fun t => c804 h h3 _x8 _x16 h16 h2 t
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p false 0 2 := fun t => c218 h _x4 t h2 h11 _x8 _x16
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c1077 h _x1 h22 h19 _x6 _x14 h8 t h20)
  have h25 : ¬ p true 4 6 := fun t => c649 h h14 h23 h1 h9 h13 t
  have h26 : ¬ p true 3 4 := fun t => c655 h h14 h23 h1 h21 h13 t
  have h27 : ¬ p false 2 3 := fun t => c798 h h3 _x8 t h2 _x20 h24
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h27 t)
  have h29 : ¬ p true 1 5 := fun t => c287 h h4 h17 t h1 h28 h13
  have h30 : ¬ p true 4 5 := fun t => c723 h h4 h14 t h1 h28 h13
  exact c1287 h h18 h7 h29 h10 h15 h26 h30 h25
theorem c17110 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h4 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 h5 h0 h3
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c10284 h h8 t
  have h10 : ¬ p false 3 5 := fun t => c16426 h t _x20 h2 h3 h9 h5 _x14 _x4 _x1
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c17108 h t h11 _x20 h1 _x4 _x8 _x1
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c17109 h t _x20 _x14 _x6 _x4 _x8 _x1
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c16438 h t h15 h4 _x20 h2 h3 _x8 h5 _x14 _x4 h6
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c460 h _x4 t h5 h13 h3 h17
  have h19 : ¬ p false 2 3 := fun t => c798 h h3 _x8 t h5 _x20 h17
  exact c972 h _x1 h18 h7 _x6 h19 h14 h10 h4
theorem c17111 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 4 6 := fun t => c17110 h t _x14 _x6 _x4 _x8 _x1
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h5 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : ¬ p false 3 5 := fun t => c16455 h t h5 _x16 h0 h3 h4 _x8 h7 _x14 _x4 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c711 h h3 h8 t h2 h10 h6
  have h12 : ¬ p true 0 2 := fun t => c649 h h8 t h2 h10 h6 h1
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : ¬ p false 0 5 := fun t => c94 h t h14 h13 _x16 _x8 h4
  have h16 : ¬ p false 1 6 := fun t => c218 h _x4 h14 h7 t _x8 _x16
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c1869 h h15 _x14 h9 t _x6 h16 h5 h0)
  have h19 : ¬ p true 2 3 := fun t => c729 h h17 h8 h1 h6 t h2
  have h20 : ¬ p false 2 3 := fun t => c84 h _x4 h14 t _x8 h4 h18
  exact c12 h h20 h19
theorem c17112 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c17111 h t _x14 _x6 _x4 _x8 _x1
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 4 6 := fun t => c17110 h t _x14 _x6 _x4 _x8 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h8 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 _x8 _x17 t
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c531 h h6 h12 t h14 h2 h9
  have h16 : ¬ p true 2 3 := fun t => c723 h h6 h11 h14 h5 t h9
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c88 h _x4 _x2 h17 _x17 h7 t
  have h19 : ¬ p false 0 5 := fun t => c16751 h _x2 h18 h1 t h10 h8 _x6 h4 h15 _x8 _x17 h6 h7 _x4 h12
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c1018 h _x1 t h19 _x6 h18 h1 h13 h3)
  have h22 : ¬ p true 2 4 := fun t => c733 h h6 h20 h5 t h2 h9
  have h23 : ¬ p false 2 4 := fun t => c126 h _x4 h21 _x17 h7 h0 t
  exact c13 h h23 h22
theorem c17114 (_x13 : p false 2 4) (_x17 : p false 3 5) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h4 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 h2 h0 _x13
  exact c16471 h _x13 h4 _x16 _x17 h1 _x20 _x27 h2 _x8 h3 _x35 _x4 _x1
theorem c17115 (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c17111 h t _x14 _x6 _x4 _x8 _x1
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 4 6 := fun t => c17110 h t _x14 _x6 _x4 _x8 _x1
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 0 2 := fun t => c17112 h t _x17 _x14 _x6 _x4 _x8 _x1
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c655 h h9 h12 h4 t h7 h2
  have h14 : ¬ p true 4 5 := fun t => c651 h h5 h12 h4 t h2 h7
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : ¬ p false 2 4 := fun t => c17114 h t _x17 h1 h3 h4 h5 _x4 _x8 _x1
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c185 h h12 h10 t h7 h2 h18
  have h20 : ¬ p true 0 5 := fun t => c733 h h5 t h4 h18 h2 h7
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h23 : ¬ p false 0 3 := fun t => c560 h _x4 t _x8 h21 h15 h16
  have h24 : ¬ p false 1 4 := fun t => c468 h h22 _x4 t h0 h8 h15
  exact c1030 h _x1 h11 h23 _x6 h24 h17 h1 h3
theorem c17116 (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x23 : ¬ p true 0 2) (_x31 : ¬ p true 1 5) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : ¬ p true 2 4 := fun t => c711 h _x27 h0 t _x35 _x38 _x39
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 3 := fun t => c723 h _x27 h0 _x40 _x35 t _x39
  have h4 : ¬ p true 1 4 := fun t => c519 h _x27 h2 t _x40 _x38 _x39
  have h5 : ¬ p true 1 6 := fun t => c541 h h0 h2 t _x39 _x38 _x40
  exact c1190 h _x29 h4 _x31 h5 _x23 h3 h1 _x36
theorem c17117 (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h2 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p false 4 6 := fun t => c17110 h t _x14 _x6 _x4 _x8 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c17111 h t _x14 _x6 _x4 _x8 _x1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p false 3 5 := fun t => c17115 h t _x14 _x6 _x4 _x8 _x1
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c6727 h h12 _x6 t
  have h15 : ¬ p true 2 4 := fun t => c711 h h0 h5 t h7 h13 h3
  have h16 : ¬ p true 1 5 := fun t => c529 h h5 h6 t h13 h3 h9
  have h17 : ¬ p true 0 2 := fun t => c649 h h5 t h7 h13 h3 h9
  have h18 : ¬ p true 2 6 := fun t => c719 h h0 h5 h11 h13 h7 t
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h21 : ¬ p true 4 5 := fun t => c17116 h t h18 h17 h16 h14 h13 h7 h0 h3 _x1
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p false 1 6 := fun t => c460 h _x4 h20 h4 t h1 h22
  have h24 : ¬ p false 2 3 := fun t => c84 h _x4 h20 t _x8 h1 h22
  have h25 : ¬ p false 0 3 := fun t => c96 h t h20 h19 h22 h1 _x8
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h28 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  have h29 : ¬ p false 1 4 := fun t => c16836 h h20 h8 h3 h25 _x6 t h10 h4 _x8 h12 h1 _x4
  have h30 : ¬ p true 5 6 := fun t => c547 h h5 h6 h26 t h13 h11
  have h31 : ¬ p true 0 5 := fun t => c543 h t h6 h26 h9 h11 h13
  have h32 : ¬ p true 1 4 := fun t => c16852 h h27 h31 h16 h9 h28 h21 h3 h18 h30 t h0 h6
  exact c9 h h29 h32
theorem c17118 (_x17 : p false 3 5) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h2 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h1 _x20
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h5 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 h1 h0 h4
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h8 : ¬ p false 3 4 := fun t => c808 h h4 _x8 t _x20 h1 h7
  have h9 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 1 4 := fun t => c812 h t _x8 _x17 h7 h1 _x20
  have h12 : ¬ p false 4 5 := fun t => c784 h _x8 h0 h1 _x20 t _x17
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c1021 h _x1 h2 h5 _x6 h11 t h8 h12)
  have h16 : ¬ p true 1 6 := fun t => c579 h h6 h3 h10 t h13 h14
  have h17 : ¬ p false 1 6 := fun t => c810 h t _x8 _x17 h7 h15 _x20
  exact c11 h h17 h16
theorem c17119 (_x40 : p true 4 5) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c17118 h t _x20 _x6 _x4 _x8 _x1
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 h4 h0 h3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c10284 h h6 t
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h9 : ¬ p false 3 4 := fun t => c808 h h3 _x8 t _x20 h4 h8
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p true 1 5 := fun t => c531 h h11 h15 t _x40 h10 h13
  have h17 : ¬ p true 1 4 := fun t => c519 h h11 h15 t _x40 h2 h13
  have h18 : ¬ p true 1 6 := fun t => c541 h h14 h15 t h13 h2 _x40
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : ¬ p false 0 2 := fun t => c452 h _x4 t h8 h3 h20 _x20
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c972 h _x1 h21 h5 _x6 t h9 h1 h12)
  have h24 : ¬ p true 2 5 := fun t => c651 h h11 h22 t _x40 h10 h13
  have h25 : ¬ p true 2 4 := fun t => c639 h h11 h22 t _x40 h2 h13
  have h26 : ¬ p true 2 6 := fun t => c661 h h14 h22 t h13 h2 _x40
  have h27 : ¬ p false 5 6 := fun t => c796 h h19 _x8 h23 h8 t _x20
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c1187 h h7 h17 h16 h18 t h25 h24 h26)
  have h29 : p true 5 6 := Classical.byContradiction (fun t => c21 h h27 t)
  exact c623 h h11 h22 h28 h10 _x40 h29
theorem c17120 (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h3 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 h4 h0 h2
  have h8 : ¬ p false 3 4 := fun t => c808 h h2 _x8 t _x20 h4 h1
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p false 3 5 := fun t => c17118 h t _x20 _x6 _x4 _x8 _x1
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c17119 h t _x20 _x6 _x4 _x8 _x1
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c798 h h2 _x8 t h4 _x20 h13
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c972 h _x1 t h7 _x6 h14 h8 h10 h3)
  have h16 : ¬ p false 1 6 := fun t => c452 h _x4 h15 h1 h2 t _x20
  have h17 : ¬ p false 5 6 := fun t => c436 h _x4 h15 h0 h2 t _x20
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  exact c547 h h5 h6 h18 h19 h11 h9
theorem c17121 (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h2 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h1
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h4 : ¬ p false 0 2 := fun t => c98 h _x4 t h1 h3 _x8 _x16
  have h5 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h6 : ¬ p false 2 4 := fun t => c112 h _x4 _x3 _x8 h3 h1 t
  have h7 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 _x17 h1 h0 t
  exact c1024 h _x1 h4 h2 _x6 h7 h6 _x19 h5
theorem c17122 (_x13 : p false 2 4) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h1 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h3 : ¬ p false 5 6 := fun t => c804 h h0 _x8 _x16 _x13 h2 t
  exact c16454 h _x13 h3 _x17 h1 _x16 _x20 h0 _x8 h2 _x4 _x1
theorem c17123 (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h2 : ¬ p false 2 4 := fun t => c17122 h t _x16 _x17 h1 _x4 _x8 _x1
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h4 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h3
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h6 : ¬ p false 0 2 := fun t => c98 h _x4 t h3 h5 _x8 _x16
  have h7 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h9 : ¬ p false 0 3 := fun t => c17121 h t _x19 _x16 _x17 _x6 _x4 _x8 _x1
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c1024 h _x1 h6 h4 _x6 t h2 _x19 h1)
  exact c16744 h _x16 h6 h9 h10 h4 h8 h7 h1 _x17 h3 _x1
theorem c17124 (_x16 : p false 3 4) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h4 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h6 : ¬ p false 0 2 := fun t => c98 h _x4 t h2 h3 _x8 _x16
  have h7 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h2
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c17123 h t _x16 _x17 _x6 _x4 _x8 _x1)
  have h9 : ¬ p false 1 6 := fun t => c806 h t _x8 _x16 h8 h2 h5
  have h10 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h2 h8
  have h11 : ¬ p false 5 6 := fun t => c788 h _x8 h0 h5 t h8 _x16
  exact c1128 h _x1 h6 h10 h7 h9 h4 h1 h11
theorem c17125 (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c17124 h t _x17 _x6 _x4 _x8 _x1
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 1 5 := fun t => c531 h h1 h0 t h6 h5 h3
  have h8 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h13 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h10 _x17 _x8 t
  have h14 : ¬ p false 0 5 := fun t => c16751 h _x2 h13 h4 t h12 h2 _x6 h9 h7 _x8 _x17 h1 h11 _x4 h0
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c1018 h _x1 t h14 _x6 h13 h4 _x19 h8)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h17 : ¬ p false 1 6 := fun t => c340 h h15 _x2 h12 t h11 _x17
  have h18 : ¬ p true 1 6 := fun t => c539 h h16 h0 t h3 h5 h6
  exact c11 h h17 h18
theorem c17126 (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 3 4 := fun t => c17124 h t _x17 _x6 _x4 _x8 _x1
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 0 2 := fun t => c17125 h t _x19 _x17 _x6 _x4 _x8 _x1
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 2 5 := fun t => c651 h h0 h7 t h3 h5 h2
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 1 5 := fun t => c531 h h0 h9 t h3 h5 h2
  have h11 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c1022 h _x1 h6 _x5 _x6 t h4 _x19 h11)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1023 h _x1 h6 _x5 _x6 t h4 _x19 h11)
  have h19 : ¬ p true 1 3 := fun t => c10284 h h16 t
  have h20 : ¬ p true 1 6 := fun t => c539 h h16 h9 t h2 h5 h3
  have h21 : ¬ p true 2 3 := fun t => c631 h h16 h7 t h2 h12 h3
  have h22 : ¬ p true 2 6 := fun t => c659 h h16 h7 t h2 h5 h3
  have h23 : ¬ p false 0 3 := fun t => c112 h _x4 t _x8 h14 h13 h17
  have h24 : ¬ p false 5 6 := fun t => c816 h h18 _x8 _x17 t h15 h17
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h27 : ¬ p true 2 4 := fun t => c641 h h25 h7 t h3 h26 h2
  have h28 : ¬ p true 1 4 := fun t => c517 h h16 h9 t h5 h2 h26
  exact c1187 h h19 h28 h10 h20 h21 h27 h8 h22
theorem c17127 (_x19 : ¬ p false 4 5) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c17124 h t _x17 _x6 _x4 _x8 _x1
  have h2 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h5 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 2 := fun t => c17125 h t _x19 _x17 _x6 _x4 _x8 _x1
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c17126 h t _x19 _x17 _x6 _x4 _x8 _x1)
  have h10 : ¬ p false 1 4 := fun t => c16750 h t h9 h6 h3 _x8 _x17 h4 _x4 h7
  have h11 : ¬ p false 2 4 := fun t => c134 h h9 _x4 t h0 _x8 _x17
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c1028 h _x1 h8 t _x6 h10 h1 _x19 h2)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c2022 h h5 h1 _x19 h10 t h11 _x6 _x8 h12 h9 h0)
  exact c352 h h9 h12 _x8 h13 h6 h4
theorem c17128 (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c1128 h _x1 _x2 _x3 _x5 _x11 h2 _x20 t)
  have h7 : ¬ p true 2 3 := fun t => c189 h h0 h4 h5 h1 _x37 t
  have h8 : ¬ p false 2 3 := fun t => c800 h _x9 _x8 t h3 h6 _x19
  exact c12 h h8 h7
theorem c17129 (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 3 := fun t => c10284 h h1 t
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c17127 h t _x17 _x6 _x4 _x8 _x1)
  have h4 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 _x8 _x17 h3
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h7 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h6 h3
  have h8 : ¬ p false 3 4 := fun t => c17124 h t _x17 _x6 _x4 _x8 _x1
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c17128 h t _x9 _x5 h4 h7 h3 h9 h10 _x4 _x8 _x1)
  have h18 : ¬ p false 2 4 := fun t => c814 h h17 _x8 _x17 h3 t h15
  have h19 : ¬ p false 2 3 := fun t => c844 h h17 _x9 h3 _x17 t h15
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : ¬ p true 3 5 := fun t => c643 h h1 h5 h20 h11 h14 t
  have h23 : ¬ p true 1 6 := fun t => c185 h h5 h16 t h14 h9 h20
  have h24 : ¬ p true 1 2 := fun t => c147 h h12 h16 t h20 h9 h14
  have h25 : ¬ p true 2 5 := fun t => c733 h h12 h1 t h20 h9 h14
  have h26 : ¬ p true 5 6 := fun t => c637 h h1 h5 h20 h9 h14 t
  have h27 : ¬ p true 4 5 := fun t => c739 h h12 h1 t h20 h21 h14
  have h28 : ¬ p true 1 4 := fun t => c177 h h5 h16 t h11 h14 h21
  exact c1337 h h24 h2 h28 h23 h25 h22 h27 h26
theorem c17130 (_x5 : ¬ p false 0 5) (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c17127 h t _x17 _x6 _x4 _x8 _x1)
  have h2 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 _x8 _x17 h1
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c17124 h t _x17 _x6 _x4 _x8 _x1
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h14 : ¬ p false 1 4 := fun t => c17129 h t _x5 _x17 _x6 _x4 _x8 _x1
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c1025 h _x1 h2 _x5 _x6 h14 t h4 h6)
  have h17 : ¬ p true 1 5 := fun t => c613 h h8 h13 t h15 h5 h10
  have h18 : ¬ p true 2 3 := fun t => c177 h h3 h12 h15 h7 h10 t
  have h19 : ¬ p true 2 6 := fun t => c173 h h3 h12 h15 h5 h10 t
  have h20 : ¬ p true 1 2 := fun t => c195 h h8 h3 t h15 h5 h10
  have h21 : ¬ p true 3 5 := fun t => c523 h h13 h12 h15 h7 h10 t
  have h22 : ¬ p true 5 6 := fun t => c517 h h13 h12 h15 h5 h10 t
  have h23 : ¬ p false 1 6 := fun t => c814 h t _x8 _x17 h1 h16 h11
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h25 : ¬ p true 4 5 := fun t => c539 h h13 h12 h24 h10 h5 t
  have h26 : ¬ p true 2 4 := fun t => c185 h h3 h12 h24 h10 h5 t
  exact c1537 h h20 h18 h26 h19 h17 h21 h25 h22
theorem c17131 (_x17 : p false 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 4 := fun t => c17124 h t _x17 _x6 _x4 _x8 _x1
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c17127 h t _x17 _x6 _x4 _x8 _x1)
  have h8 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h3 h7
  have h9 : ¬ p false 0 2 := fun t => c72 h _x4 t h0 _x8 _x17 h7
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c17130 h t _x17 _x6 _x4 _x8 _x1)
  have h11 : ¬ p false 1 4 := fun t => c16750 h t h10 h4 h2 _x8 _x17 h3 _x4 h5
  have h12 : ¬ p false 2 4 := fun t => c134 h h10 _x4 t h0 _x8 _x17
  exact c1030 h _x1 h9 h8 _x6 h11 h12 h6 h1
theorem c17132 (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : ¬ p false 3 5 := fun t => c17131 h t _x6 _x4 _x8 _x1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c529 h h6 h1 t h8 h3 h5
  have h10 : ¬ p true 1 3 := fun t => c6727 h h7 _x6 t
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h15 : ¬ p false 0 2 := fun t => c98 h _x4 t h11 h13 _x8 _x16
  have h16 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 h11
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : ¬ p false 0 3 := fun t => c16809 h t h3 h17 _x8 h8 h12 h13 h11 _x4
  have h19 : ¬ p false 5 6 := fun t => c6083 h _x8 h13 t h14 h0 h3 _x16 h17 h8 h12
  have h20 : ¬ p true 2 5 := fun t => c649 h h6 h17 t h8 h3 h5
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1128 h _x1 h15 h18 h16 t h2 h4 h19)
  have h23 : ¬ p false 4 5 := fun t => c806 h h22 _x8 _x16 t h11 h14
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h25 : ¬ p true 2 6 := fun t => c661 h h6 h17 t h3 h8 h24
  exact c16840 h h24 h20 h17 h9 h5 h25 h3 h21 h10 h8 h12 h1
theorem c17133 (_x40 : p true 4 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c17132 h t _x6 _x4 _x8 _x1
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : ¬ p false 3 5 := fun t => c17131 h t _x6 _x4 _x8 _x1
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c529 h h7 h2 t h9 h4 h6
  have h11 : ¬ p true 1 3 := fun t => c6727 h h8 _x6 t
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h16 : ¬ p true 1 6 := fun t => c541 h h7 h2 t h4 h9 _x40
  have h17 : ¬ p true 1 4 := fun t => c519 h h13 h2 t _x40 h9 h4
  have h18 : ¬ p true 5 6 := fun t => c2332 h h1 h9 t h6 _x40 h4
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h22 : ¬ p false 0 2 := fun t => c456 h _x4 t h12 h21 h19 h20
  have h23 : ¬ p false 0 5 := fun t => c472 h t _x4 h20 h19 h15 h12
  have h24 : ¬ p false 0 3 := fun t => c16830 h t h20 h1 h15 _x8 h9 h14 h12 _x4
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h26 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h28 : ¬ p true 2 5 := fun t => c649 h h7 h25 t h9 h4 h6
  have h29 : ¬ p true 2 6 := fun t => c663 h h26 h25 t h6 h1 h9
  exact c16840 h _x40 h28 h25 h10 h6 h29 h4 h27 h11 h9 h13 h2
theorem c17134 (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h2 : ¬ p true 4 5 := fun t => c17133 h t _x6 _x4 _x8 _x1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h1 h3
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c17132 h t _x6 _x4 _x8 _x1
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h13 : ¬ p false 3 5 := fun t => c17131 h t _x6 _x4 _x8 _x1
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c529 h h12 h7 t h14 h9 h11
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h19 : ¬ p false 1 4 := fun t => c16836 h _x2 h10 h9 h4 _x6 t h6 h18 _x8 h13 h17 _x4
  have h20 : ¬ p false 1 6 := fun t => c460 h _x4 _x2 h18 t h17 h3
  have h21 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 h17 h3
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h25 : ¬ p true 0 5 := fun t => c523 h t h7 h22 h11 h9 h14
  have h26 : ¬ p true 5 6 := fun t => c577 h h12 h5 h14 t h23 h22
  have h27 : ¬ p true 2 6 := fun t => c175 h h5 h7 h22 h11 t h24
  exact c16852 h h24 h25 h15 h11 h5 h2 h9 h27 h26 h22 h16 h7
theorem c17135 (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p false 3 5 := fun t => c17131 h t _x6 _x4 _x8 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : ¬ p false 0 2 := fun t => c17134 h t _x6 _x4 _x8 _x1
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c649 h h6 h8 t h5 h1 h3
  have h10 : ¬ p true 4 5 := fun t => c17133 h t _x6 _x4 _x8 _x1
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c17132 h t _x6 _x4 _x8 _x1
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p true 1 5 := fun t => c529 h h6 h14 t h5 h1 h3
  have h16 : ¬ p true 1 3 := fun t => c6727 h h4 _x6 t
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c972 h _x1 h7 _x5 _x6 t h12 h4 h0)
  have h20 : ¬ p true 1 4 := fun t => c523 h h18 h14 t h3 h1 h5
  have h21 : ¬ p true 2 4 := fun t => c643 h h18 h8 t h3 h1 h5
  have h22 : ¬ p true 2 6 := fun t => c663 h h18 h8 t h3 h13 h5
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h24 : ¬ p true 5 6 := fun t => c16841 h h18 h21 h20 t h9 h8 h15 h3 h22 h13 h16 h5 h14
  have h25 : ¬ p false 5 6 := fun t => c800 h h23 _x8 h19 h17 t h11
  exact c21 h h25 h24
theorem c17136 (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h2 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c17117 h t _x6 _x4 _x8 _x1)
  have h7 : ¬ p false 4 6 := fun t => c17120 h t _x6 _x4 _x8 _x1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 3 5 := fun t => c17131 h t _x6 _x4 _x8 _x1
  have h10 : ¬ p false 3 4 := fun t => c17132 h t _x6 _x4 _x8 _x1
  have h11 : ¬ p true 4 5 := fun t => c17133 h t _x6 _x4 _x8 _x1
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 h6 h12
  have h14 : ¬ p false 0 2 := fun t => c17134 h t _x6 _x4 _x8 _x1
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c17135 h t _x6 _x4 _x8 _x1)
  have h17 : ¬ p false 1 4 := fun t => c16842 h h16 h7 h13 _x6 t h10 h4 _x8 h9 h6 _x4
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c1030 h _x1 h14 h13 _x6 h17 t h10 h7)
  have h20 : ¬ p true 2 3 := fun t => c177 h h15 h5 h18 h8 h3 t
  have h21 : ¬ p false 2 3 := fun t => c136 h h16 _x4 h19 t _x8 h1
  exact c12 h h21 h20
theorem c17137 (_x20 : p false 4 6) (_x2 : p false 0 2) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 5 := fun t => c482 h _x6 _x4 t _x10 h0 _x15
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h3 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 h0 _x15
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 _x15 h0 _x10
  have h7 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 _x15 _x20
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h9 : ¬ p true 1 6 := fun t => c539 h h8 _x22 t h5 h4 h2
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c452 h _x4 _x2 t _x10 h10 _x20
  exact c16480 h _x2 h10 _x18 h6 h7 _x20 _x6 _x10 _x8 h11 _x4
theorem c17138 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h2 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c17136 h t _x4 _x8 _x1)
  have h5 : ¬ p false 4 6 := fun t => c17137 h t _x2 h4 h3 h2 h1 _x4 _x8 h0
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16484 h _x17 h5 h4 h3 _x8 h1 t _x4 _x1)
  have h7 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 h6 _x17 _x8 t
  exact c16874 h _x2 h1 h7 _x8 h4 h3 h6 _x4 h0
theorem c17139 (_x2 : p false 0 2) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c17136 h t _x4 _x8 _x1)
  have h4 : ¬ p false 4 5 := fun t => c482 h h3 _x4 t h1 h0 h2
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 3 4 := fun t => c258 h h3 _x4 t _x8 h0 h2
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 4 6 := fun t => c17137 h t _x2 h3 h1 h8 h2 _x4 _x8 h10
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p false 3 5 := fun t => c17138 h t _x2 _x4 _x8 _x1
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c2332 h h7 h14 t h12 h5 h9
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c474 h h3 _x4 t h0 h1 h16
  have h18 : ¬ p false 2 3 := fun t => c322 h h3 _x2 t _x8 h1 h16
  have h19 : ¬ p false 0 3 := fun t => c344 h t _x2 h2 h16 h1 _x8
  have h20 : ¬ p false 1 4 := fun t => c464 h _x4 _x2 h2 h16 h1 t
  exact c1617 h h19 h18 h13 h8 h20 h17 h4 h11
theorem c17141 (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h3 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 h2 h0 h1
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c10284 h h4 t
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c17136 h t _x4 _x8 _x1)
  have h7 : ¬ p false 4 5 := fun t => c482 h h6 _x4 t h1 h0 h2
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c258 h h6 _x4 t _x8 h0 h2
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p true 0 6 := fun t => c16438 h h8 h10 h11 _x20 t h1 _x8 h2 _x14 _x4 h12
  exact c16482 h _x20 h13 h1 h5 h2 _x14 _x4 _x1
theorem c17142 (_x20 : p false 4 6) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c17139 h t _x4 _x8 _x1
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c17136 h t _x4 _x8 _x1)
  have h5 : ¬ p false 4 5 := fun t => c482 h h4 _x4 t h2 h0 h3
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p false 3 4 := fun t => c258 h h4 _x4 t _x8 h0 h3
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 h3 h0 h2
  have h13 : ¬ p false 0 3 := fun t => c228 h _x4 t _x8 h0 h3 _x20
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h15 : ¬ p true 1 6 := fun t => c539 h h14 h11 t h10 h8 h6
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c17141 h t _x20 _x4 _x8 _x1)
  have h18 : ¬ p false 1 4 := fun t => c470 h h4 _x4 t h2 h17 h3
  have h19 : ¬ p false 2 4 := fun t => c478 h h4 _x4 t h17 h2 h16
  exact c1036 h _x1 h1 h13 h12 h18 h19 h7 h5
theorem c17143 (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 4 6 := fun t => c17142 h t _x4 _x8 _x1
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : ¬ p false 0 2 := fun t => c17139 h t _x4 _x8 _x1
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c17136 h t _x4 _x8 _x1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h6 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : ¬ p false 3 5 := fun t => c16484 h t h0 h4 h5 _x8 h8 _x14 _x4 _x1
  have h12 : ¬ p true 3 5 := fun t => c649 h h9 h3 h10 t h7 h1
  exact c17 h h11 h12
theorem c17144 (_x4 : p false 0 4) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c17031 h t _x4 _x1 _x8)
  have h3 : ¬ p false 3 6 := fun t => c17087 h t _x4 _x8 _x1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c17107 h t _x4 _x8 _x1)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c17136 h t _x4 _x8 _x1)
  have h7 : ¬ p false 3 4 := fun t => c258 h h6 _x4 t _x8 h0 h2
  have h8 : ¬ p false 4 5 := fun t => c482 h h6 _x4 t h5 h0 h2
  have h9 : ¬ p false 0 2 := fun t => c17139 h t _x4 _x8 _x1
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p false 4 6 := fun t => c17142 h t _x4 _x8 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c17143 h t _x4 _x8 _x1)
  have h14 : ¬ p false 1 4 := fun t => c470 h h6 _x4 t h5 h13 h2
  have h15 : ¬ p false 0 3 := fun t => c350 h h6 t _x8 h5 h13 h2
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c1033 h _x1 h9 h15 t h14 h7 h8 h11)
  have h18 : ¬ p true 2 3 := fun t => c177 h h10 h1 h16 h12 h4 t
  have h19 : ¬ p false 2 3 := fun t => c372 h h6 h17 h5 _x8 t h2
  exact c12 h h19 h18
theorem c17145 (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 2 4 := fun t => c411 h h3 h6 h1 h7 t _x36
  have h9 : ¬ p true 1 6 := fun t => c421 h h5 h6 t _x36 h2 h7
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : ¬ p false 0 3 := fun t => c216 h t _x2 h10 _x20 h11 _x8
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1069 h _x1 h12 h4 _x6 _x10 _x14 _x19 t)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c1071 h _x1 h12 h4 _x6 _x10 _x14 t _x19)
  exact c764 h _x8 h0 h10 _x20 h13 h14
theorem c17146 (_x40 : p true 4 5) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 4 := fun t => c411 h _x27 h2 _x31 _x40 t _x36
  have h4 : ¬ p true 1 6 := fun t => c421 h h1 h2 t _x36 _x35 _x40
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  exact c758 h h6 h0 h5 _x19 _x17 _x18
theorem c17147 (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p true 1 3 := fun t => c351 h _x27 _x24 t _x31 _x35 _x36
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 6 := fun t => c289 h _x24 h1 _x31 _x35 _x36 t
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p true 4 6 := fun t => c409 h h3 h1 _x31 _x35 _x36 t
  have h5 : ¬ p true 2 3 := fun t => c359 h _x27 _x24 t _x35 _x31 _x32
  have h6 : ¬ p true 3 5 := fun t => c301 h _x24 h1 _x32 _x36 _x35 t
  exact c13996 h _x35 h3 h2 _x40 h4 h5 _x32 h6 _x31 _x36 _x27 h0
theorem c17148 (_x17 : p false 3 5) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 1 4 := fun t => c471 h _x27 h1 t _x31 h2 h3
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 0 3 := fun t => c76 h t _x2 h0 h5 _x19 _x17
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c289 h h8 h6 _x31 h2 h3 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 4 5 := fun t => c17146 h t h10 _x17 _x19 _x31 h2 h3 _x27 _x1
  have h12 : ¬ p true 1 6 := fun t => c17147 h t h11 h8 _x31 h2 h3 _x27 _x1
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c746 h h13 h0 t _x17 _x19 _x20
  have h15 : ¬ p false 2 4 := fun t => c758 h h13 h0 t _x19 _x17 h10
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c932 h _x1 h7 _x4 t h14 h15 _x14 _x15)
  exact c438 h h16 _x2 h0 h13 _x20 _x19
theorem c17149 (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c16192 h _x20 _x5 _x2 _x9 _x3 _x12 _x17 t _x10 _x15 _x14)
  exact c200 h _x3 _x2 h0 h1 _x20 _x16
theorem c17150 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 1 4 := fun t => c471 h h3 h5 t h7 h1 h2
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c17145 h t _x10 _x14 _x2 _x20 h2 _x6 _x8 _x1)
  have h11 : ¬ p false 3 5 := fun t => c17148 h t h10 h7 _x14 _x2 _x20 _x15 h3 h4 _x1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c719 h h3 h5 t h12 h1 h2
  have h14 : ¬ p true 2 3 := fun t => c291 h h3 h6 h7 h12 t h2
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 h15 h10
  have h18 : ¬ p false 0 3 := fun t => c17149 h t h17 h16 h15 h11 h9 _x10 _x14 _x2 _x20 _x15
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c1070 h _x1 h18 h4 _x6 _x10 _x14 h11 t)
  have h21 : ¬ p true 3 6 := fun t => c289 h h19 h6 h7 h1 h2 t
  have h22 : ¬ p false 3 6 := fun t => c752 h h9 h0 h16 t h20 h10
  exact c18 h h22 h21
theorem c17151 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c196 h _x3 _x2 h0 _x9 _x20 t
  have h2 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 _x10 _x17
  have h3 : ¬ p false 3 4 := fun t => c200 h _x3 _x2 h0 _x11 _x20 t
  have h4 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h0 _x11 t _x17
  exact c1818 h _x4 h2 h3 _x19 _x6 _x15 h1 h4
theorem c17152 (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p true 1 4 := fun t => c399 h h1 h2 t h5 h3 h4
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : ¬ p true 1 6 := fun t => c421 h h8 h2 t h4 h3 h5
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c17151 h t _x17 h7 h10 _x19 _x10 _x2 _x20 _x15 _x6 _x4
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c701 h h8 h12 t h4 h3 h5
  have h14 : ¬ p true 3 4 := fun t => c687 h h1 h12 t h5 h3 h4
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : ¬ p false 2 4 := fun t => c762 h _x10 h0 t _x20 h15 _x17
  have h18 : ¬ p true 1 5 := fun t => c16932 h _x17 t _x6 h15 h16 _x14 _x10 _x15 _x1
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c927 h _x1 h11 _x4 _x6 t h17 _x14 _x15)
  have h21 : ¬ p true 3 5 := fun t => c695 h h1 h12 t h5 h19 h4
  have h22 : ¬ p false 5 6 := fun t => c744 h _x10 h0 h20 h16 _x20 t
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h24 : ¬ p true 1 2 := fun t => c393 h h8 h2 t h4 h23 h5
  have h25 : ¬ p true 2 3 := fun t => c681 h h8 h12 t h4 h23 h5
  exact c1237 h h24 h6 h18 h9 h25 h14 h21 h13
theorem c17153 (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 1 6 := fun t => c421 h h4 h5 t h2 h1 h6
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c17152 h t _x19 _x10 _x14 _x2 _x20 _x15 _x6 _x4 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c719 h h3 h4 t h10 h1 h2
  have h12 : ¬ p true 2 3 := fun t => c725 h h3 h4 h6 h10 t h2
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p false 0 3 := fun t => c200 h t _x2 h0 h8 _x20 h13
  have h16 : ¬ p false 5 6 := fun t => c744 h _x10 h0 h14 h13 _x20 t
  exact c1067 h _x1 h15 _x4 _x6 _x14 h9 _x19 h16
theorem c17154 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t _x19 _x10 _x8
  have h3 : ¬ p false 3 4 := fun t => c80 h _x3 _x2 h0 _x10 _x19 t
  have h4 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 h0 t _x19 _x17
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h7 : ¬ p true 5 6 := fun t => c395 h h1 _x22 h6 h5 _x35 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c316 h _x3 _x2 h0 _x10 h8 t
  have h10 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 h0 t h8 _x17
  exact c1836 h _x4 h4 h2 h3 _x6 h10 _x15 h9
theorem c17155 (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c750 h _x10 h0 t _x18 _x20 _x19
  have h2 : ¬ p false 2 4 := fun t => c762 h _x10 h0 t _x20 _x18 _x17
  exact c922 h _x1 _x3 _x5 _x6 h1 h2 _x14 _x15
theorem c17156 (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c1120 h _x1 _x3 _x4 _x5 _x11 _x15 _x18 t)
  have h6 : ¬ p true 2 3 := fun t => c303 h h2 h3 h4 h1 t _x35
  have h7 : ¬ p false 2 3 := fun t => c744 h _x10 h0 t _x16 _x20 h5
  exact c12 h h7 h6
theorem c17157 (_x16 : p false 3 4) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c17150 h t _x14 _x2 _x20 _x15 _x6 _x8 _x1)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c17153 h t h4 _x14 _x2 _x20 _x15 _x6 h2 _x1)
  have h6 : ¬ p false 0 3 := fun t => c17154 h t _x17 h5 h4 h3 _x2 _x15 _x6 h2 _x8 h1
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 1 5 := fun t => c17148 h _x17 h5 t _x14 _x2 _x20 _x15 h8 h2 _x1
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h12 : ¬ p false 0 5 := fun t => c74 h t _x2 h0 _x9 _x16 _x17
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 1 3 := fun t => c10284 h h13 t
  have h15 : ¬ p false 3 6 := fun t => c17155 h t h12 h6 _x17 h5 h4 _x14 _x20 _x15 _x6 _x1
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c721 h h13 h11 t h16 h10 h3
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c17156 h t h15 h12 _x16 h6 h4 h3 _x20 _x15 h2 _x1)
  have h19 : ¬ p true 4 5 := fun t => c701 h h11 h7 h16 h10 h3 t
  have h20 : ¬ p false 2 3 := fun t => c746 h h18 h0 t _x17 h5 _x20
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c922 h _x1 h6 h12 _x6 h20 t _x14 _x15)
  have h23 : ¬ p true 4 6 := fun t => c729 h h13 h11 t h16 h21 h3
  have h24 : ¬ p true 1 6 := fun t => c303 h h13 h1 t h16 h21 h3
  have h25 : ¬ p true 1 2 := fun t => c16151 h h22 h13 h18 _x20 _x17 h4 t _x8 h1
  have h26 : ¬ p false 5 6 := fun t => c764 h _x8 h0 h22 _x20 t _x17
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c1287 h h25 h14 h9 h24 t h17 h19 h23)
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h26 t)
  exact c705 h h11 h7 h16 h28 h3 h27
theorem c17158 (_x11 : ¬ p false 1 6) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 2 4 := fun t => c181 h h1 h4 h5 h2 t _x37
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c762 h _x10 h0 h7 _x20 t _x17
  have h9 : ¬ p false 5 6 := fun t => c764 h _x8 h0 h7 _x20 t _x17
  have h10 : ¬ p false 0 5 := fun t => c90 h t _x2 h7 _x9 _x8 _x17
  exact c1120 h _x1 _x3 h3 h10 _x11 _x15 h8 h9
theorem c17159 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c17150 h t _x14 _x2 _x20 _x15 _x6 _x8 _x1)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c17153 h t h4 _x14 _x2 _x20 _x15 _x6 h2 _x1)
  have h6 : ¬ p false 0 3 := fun t => c17154 h t _x17 h5 h4 h3 _x2 _x15 _x6 h2 _x8 h1
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : ¬ p false 3 4 := fun t => c17157 h t _x9 _x17 _x14 _x2 _x20 _x15 _x6 _x8 _x1
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c17158 h t h10 _x9 h6 _x17 h4 _x2 _x20 _x15 _x8 _x1)
  have h12 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 h11 _x20 h5
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c17155 h t h12 h6 _x17 h5 h4 _x14 _x20 _x15 _x6 _x1
  have h15 : ¬ p true 3 6 := fun t => c721 h h13 h8 h10 t h7 h3
  exact c18 h h14 h15
theorem c17160 (_x5 : ¬ p false 0 5) (_x30 : p true 1 4) (_x3 : ¬ p false 0 3) (_x31 : ¬ p true 1 5) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 4 5 := fun t => c399 h h0 h1 _x30 t h2 h3
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p false 3 6 := fun t => c17155 h t _x5 _x3 _x17 _x19 _x10 _x14 _x20 _x15 _x6 _x1
  have h9 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h10 : ¬ p true 1 6 := fun t => c473 h h7 h6 _x30 t h3 h2
  have h11 : ¬ p true 4 6 := fun t => c403 h h7 h1 _x30 t h3 h2
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h13 : ¬ p true 3 4 := fun t => c721 h h7 h6 t h12 h3 h2
  have h14 : ¬ p true 2 4 := fun t => c169 h h5 h1 _x30 t h3 h12
  have h15 : ¬ p true 1 2 := fun t => c249 h h6 h5 h12 h3 t _x30
  exact c1287 h h15 h9 _x31 h10 h14 h13 h4 h11
theorem c17161 (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c17150 h t _x14 _x2 _x20 _x15 _x6 _x8 _x1)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c17153 h t h2 _x14 _x2 _x20 _x15 _x6 h1 _x1)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 1 5 := fun t => c17148 h _x17 h3 t _x14 _x2 _x20 _x15 h6 h1 _x1
  have h10 : ¬ p false 0 3 := fun t => c17154 h t _x17 h3 h2 h4 _x2 _x15 _x6 h1 _x8 h8
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 1 4 := fun t => c17159 h t _x17 _x14 _x2 _x20 _x15 _x6 _x8 _x1
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c399 h h6 h8 h13 t h4 h5
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c17160 h t h13 h10 h9 _x17 h3 h2 _x14 _x20 _x15 _x6 _x1)
  have h16 : ¬ p false 3 4 := fun t => c70 h h15 _x2 h0 _x8 t h3
  have h17 : ¬ p false 1 6 := fun t => c438 h h15 _x2 h0 t _x20 h3
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p true 3 5 := fun t => c719 h h6 h7 h18 t h4 h5
  have h21 : ¬ p true 2 3 := fun t => c171 h h6 h8 h13 h18 t h5
  have h22 : ¬ p true 0 2 := fun t => c221 h h11 t h5 h19 h13 h18
  have h23 : ¬ p true 1 2 := fun t => c243 h h6 h11 h18 h13 t h5
  have h24 : ¬ p true 2 4 := fun t => c181 h h11 h8 h19 h5 t h18
  have h25 : ¬ p true 0 5 := fun t => c473 h t h7 h13 h19 h5 h4
  exact c1561 h h22 h23 h21 h24 h25 h9 h20 h14
theorem c17162 (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x38 : p true 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h5 : ¬ p true 4 6 := fun t => c693 h h2 h4 _x38 h1 h3 t
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 1 6 := fun t => c301 h h4 h6 t h3 h1 _x38
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 3 4 := fun t => c719 h h8 h2 t _x38 h1 h3
  have h10 : ¬ p false 2 3 := fun t => c750 h _x10 h0 t _x18 _x20 _x19
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c922 h _x1 _x3 _x5 _x6 h10 t _x14 _x15)
  have h13 : ¬ p true 4 5 := fun t => c725 h h8 h2 t _x38 h11 h3
  have h14 : ¬ p true 1 5 := fun t => c291 h h8 h6 t _x38 h11 h3
  have h15 : ¬ p false 5 6 := fun t => c760 h _x8 h0 h12 _x19 t _x18
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c697 h h2 h4 _x38 h16 h3 t
  have h18 : ¬ p true 1 2 := fun t => c273 h h4 h6 t h3 h16 _x38
  exact c2440 h h7 h14 h18 h5 h13 h3 _x38 h9 h17 h1 h8
theorem c17163 (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c17150 h t _x14 _x2 _x20 _x15 _x6 _x8 _x1)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c17153 h t h7 _x14 _x2 _x20 _x15 _x6 h3 _x1)
  have h9 : ¬ p false 3 5 := fun t => c17161 h t _x14 _x2 _x20 _x15 _x6 _x8 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c719 h h2 h4 t h10 h6 h1
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c80 h t _x2 h0 h7 h8 h12
  have h14 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 h12 h8
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 1 6 := fun t => c301 h h15 h5 t h1 h6 h10
  have h17 : ¬ p true 4 6 := fun t => c693 h h4 h15 h10 h6 h1 t
  have h18 : ¬ p false 3 6 := fun t => c17162 h t h14 h13 h10 h8 h7 _x14 _x20 _x15 _x6 _x8 _x1
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 1 5 := fun t => c289 h h15 h5 t h6 h1 h19
  have h21 : ¬ p true 4 5 := fun t => c701 h h4 h15 h19 h1 h6 t
  have h22 : ¬ p true 2 4 := fun t => c711 h h2 h4 t h6 h10 h19
  have h23 : ¬ p true 1 2 := fun t => c267 h h2 h5 t h6 h10 h19
  exact c2440 h h16 h20 h23 h17 h21 h1 h10 h11 h22 h6 h2
theorem c17164 (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 3 4 := fun t => c531 h _x27 h1 _x31 _x40 t _x39
  have h3 : ¬ p true 1 3 := fun t => c603 h _x27 h0 _x40 _x31 t _x39
  have h4 : ¬ p true 0 3 := fun t => c581 h h0 t _x39 _x32 _x31 _x40
  have h5 : ¬ p true 3 5 := fun t => c541 h h0 h1 _x32 _x39 t _x40
  exact c1461 h _x23 _x28 _x34 _x35 h4 h3 h2 h5
theorem c17165 (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x40 : p true 4 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1457 h _x23 _x28 _x34 _x35 _x29 _x37 t _x39)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1460 h _x23 _x28 _x34 _x35 t _x29 _x37 _x39)
  exact c575 h _x27 h1 h0 _x40 _x30 _x32
theorem c17166 (_x29 : ¬ p true 1 3) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x35 : ¬ p true 2 5) (_x23 : ¬ p true 0 2) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c17165 h t _x29 _x30 _x39 _x35 _x23 _x32 _x34 _x28 _x40 _x27)
  have h1 : ¬ p true 3 5 := fun t => c599 h _x27 _x25 h0 t _x31 _x32
  have h2 : ¬ p true 0 3 := fun t => c567 h _x27 t h0 _x40 _x31 _x32
  exact c1459 h _x23 _x28 _x34 _x35 h2 _x29 h1 _x39
theorem c17167 (_x17 : p false 3 5) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 2 4 := fun t => c411 h _x27 h1 _x31 _x40 t _x36
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : ¬ p true 1 2 := fun t => c483 h _x27 h4 _x40 _x31 t _x36
  have h6 : ¬ p false 1 6 := fun t => c810 h t _x8 _x17 _x14 h3 _x20
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c461 h h4 t _x36 h7 _x31 _x40
  have h9 : ¬ p true 2 5 := fun t => c421 h h4 h1 h7 _x36 t _x40
  have h10 : ¬ p true 3 6 := fun t => c17164 h t h9 h8 h7 h2 h5 _x40 _x31 _x27 _x1
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c768 h t h0 _x14 _x17 h11 _x20
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c17166 h t h13 h10 h9 h8 h7 h2 h5 _x40 _x31 _x27 h4)
  have h15 : ¬ p false 0 5 := fun t => c642 h t _x2 h3 _x20 h11 _x17
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h14
  exact c5 h h15 h16
theorem c17168 (_x35 : p true 2 5) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 3 5 := fun t => c17167 h t h3 h1 _x14 _x2 _x20 _x36 h0 _x8 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c291 h h0 h2 h1 h5 t _x36
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c411 h h0 h2 h1 h3 t _x36
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h12 : ¬ p true 1 4 := fun t => c471 h h0 h11 t h1 _x35 _x36
  have h13 : ¬ p true 1 6 := fun t => c421 h h11 h2 t _x36 _x35 h3
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p false 5 6 := fun t => c796 h h14 _x8 h7 _x14 t _x20
  have h17 : ¬ p false 0 3 := fun t => c216 h t _x2 h9 _x20 h15 _x8
  exact c1068 h _x1 h17 h10 _x6 _x10 h4 _x19 h16
theorem c17169 (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 3 5 := fun t => c17167 h t h6 h2 h5 _x2 _x20 h4 h1 _x8 _x1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c291 h h1 h3 h2 h8 t h4
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p true 2 4 := fun t => c411 h h1 h3 h2 h6 t h4
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h14 : ¬ p false 5 6 := fun t => c796 h _x9 _x8 h10 h5 t _x20
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c1068 h _x1 t h13 _x6 _x10 h7 _x19 h14)
  have h16 : ¬ p false 1 6 := fun t => c216 h h15 _x2 h12 _x20 t _x8
  have h17 : ¬ p false 3 6 := fun t => c196 h h15 _x2 h0 _x9 _x20 t
  have h18 : ¬ p false 0 5 := fun t => c110 h t h15 _x8 _x9 h12 h5
  exact c1876 h h18 _x10 h7 _x19 _x6 h16 _x15 h17
theorem c17170 (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x29 : ¬ p true 1 3) (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 1 2 := fun t => c483 h _x27 _x25 _x40 _x31 t _x36
  have h1 : ¬ p true 0 2 := fun t => c461 h _x25 t _x36 _x32 _x31 _x40
  exact c17166 h _x29 _x30 _x39 _x35 h1 _x32 _x34 h0 _x40 _x31 _x27 _x25
theorem c17171 (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 1 2 := fun t => c483 h h3 h5 h7 h0 t h2
  have h9 : ¬ p true 2 4 := fun t => c411 h h3 h6 h0 h7 t h2
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c17167 h t h7 h0 h1 _x2 _x20 h2 h3 _x8 _x1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 1 3 := fun t => c6727 h h11 _x6 t
  have h14 : ¬ p true 2 3 := fun t => c291 h h3 h6 h0 h12 t h2
  have h15 : ¬ p true 2 5 := fun t => c17168 h t _x19 _x10 h1 _x2 _x20 h2 _x6 _x8 _x1
  have h16 : ¬ p false 1 4 := fun t => c17169 h t _x19 _x10 _x2 _x20 _x15 _x6 _x8 _x1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 3 6 := fun t => c519 h h3 h6 h17 h7 h12 t
  have h19 : ¬ p true 1 6 := fun t => c17170 h t h18 h17 h15 h13 h9 h7 h0 h2 h3 h5
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 0 3 := fun t => c216 h t _x2 h10 _x20 h20 _x8
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c1068 h _x1 h21 h4 _x6 _x10 h11 _x19 t)
  have h24 : ¬ p true 4 6 := fun t => c571 h h3 h22 h12 h0 h17 t
  have h25 : ¬ p false 3 4 := fun t => c802 h h20 _x8 t h10 h1 h23
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c1587 h h8 h14 h9 h15 h19 h18 h24 t)
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c16 h h25 t)
  exact c515 h h3 h6 h17 h27 h12 h26
theorem c17172 (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : ¬ p false 5 6 := fun t => c764 h _x8 h0 _x13 _x20 t _x17
  have h3 : ¬ p false 0 5 := fun t => c90 h t _x2 _x13 _x9 _x8 _x17
  exact c1120 h _x1 _x3 h1 h3 _x11 _x15 _x18 h2
theorem c17173 (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p false 2 4 := fun t => c17172 h t _x11 _x3 _x9 _x17 _x18 _x2 _x20 _x15 _x8 _x1
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c415 h h3 h4 _x31 t h2 h7
  have h9 : ¬ p true 3 4 := fun t => c181 h h1 h4 h5 h2 h7 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  exact c776 h _x8 h0 _x14 h10 _x20 h11
theorem c17174 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c772 h _x8 h0 _x14 _x19 _x20 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 3 := fun t => c76 h t _x2 h0 _x9 _x19 _x17
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c17173 h t h5 _x9 _x17 h1 _x31 _x14 _x2 _x20 _x15 _x8 _x1)
  have h8 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 h7 _x20 _x19
  have h9 : ¬ p false 2 3 := fun t => c746 h h7 h0 t _x17 _x19 _x20
  have h10 : ¬ p false 3 4 := fun t => c766 h h7 h0 _x14 _x17 t _x20
  have h11 : ¬ p false 2 4 := fun t => c810 h h7 _x8 _x17 _x14 t _x20
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h16 : ¬ p true 1 3 := fun t => c10284 h h12 t
  have h17 : ¬ p true 1 2 := fun t => c369 h h12 h6 h2 h3 t _x31
  have h18 : ¬ p true 1 6 := fun t => c361 h h12 h6 h13 h3 t _x31
  have h19 : ¬ p true 1 4 := fun t => c119 h h12 h6 h13 h15 t _x31
  have h20 : ¬ p true 5 6 := fun t => c295 h h6 h4 _x31 t h3 h13
  exact c16740 h h12 h20 h19 h18 h6 h17 h15 h14 h3 h2 h16 _x27
theorem c17175 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x17 : p false 3 5) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 5 6 := fun t => c764 h _x8 h0 _x13 _x20 t _x17
  have h4 : ¬ p false 0 5 := fun t => c106 h t _x3 _x8 h0 _x13 _x19
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h7 : ¬ p true 2 4 := fun t => c415 h h1 h2 _x31 h5 _x36 t
  have h8 : ¬ p true 0 2 := fun t => c465 h h1 t _x36 h5 _x31 _x30
  have h9 : ¬ p true 3 4 := fun t => c517 h h6 h2 _x30 t _x39 h5
  have h10 : ¬ p true 0 3 := fun t => c585 h h1 t _x39 h5 _x31 _x30
  have h11 : ¬ p true 1 2 := fun t => c469 h h6 h1 _x30 t _x36 h5
  have h12 : ¬ p true 1 3 := fun t => c10284 h h6 t
  exact c1461 h h8 h11 h7 _x35 h10 h12 h9 _x38
theorem c17176 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c17171 h t _x10 _x2 _x20 _x15 _x6 _x8 _x1)
  have h3 : ¬ p false 3 6 := fun t => c772 h _x8 h0 h1 h2 _x20 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : ¬ p false 1 4 := fun t => c17174 h t _x17 h2 h5 h1 _x2 _x20 _x15 h6 _x8 _x1
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c591 h h6 h7 h9 h5 t h4
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p true 2 5 := fun t => c471 h h6 h7 h9 h5 t h11
  have h13 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p false 2 4 := fun t => c17175 h t _x3 h10 h12 h9 _x17 h4 h2 h5 _x20 h11 _x8 _x1
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 5 6 := fun t => c415 h h7 h14 h5 t h11 h16
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c776 h _x8 h0 h1 h18 _x20 t
  have h20 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 h0 t h18 _x17
  exact c1836 h h13 h8 h15 h19 _x6 h20 _x15 h3
theorem c17177 (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c17171 h t _x10 _x2 _x20 _x15 _x6 _x8 _x1)
  have h3 : ¬ p false 3 6 := fun t => c772 h _x8 h0 h1 h2 _x20 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 1 4 := fun t => c17174 h t _x17 h2 h5 h1 _x2 _x20 _x15 h7 _x8 _x1
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p false 0 3 := fun t => c17176 h t _x17 _x10 _x2 _x20 _x15 _x6 _x8 _x1
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c585 h h8 h13 h4 t h5 h11
  have h15 : ¬ p true 2 4 := fun t => c169 h h13 h9 h11 t h6 h4
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  exact c764 h _x8 h0 h17 _x20 h16 _x17
theorem c17178 (_x10 : ¬ p false 1 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c17171 h t _x10 _x2 _x20 _x15 _x6 _x8 _x1)
  have h9 : ¬ p false 3 6 := fun t => c772 h _x8 h0 h1 h8 _x20 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c17177 h t _x10 _x2 _x20 _x15 _x6 _x8 _x1
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c291 h h3 h6 h7 h12 t h2
  have h14 : ¬ p true 1 4 := fun t => c591 h h3 h5 t h7 h12 h10
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : ¬ p false 1 6 := fun t => c794 h t _x8 h15 h1 h8 _x20
  have h18 : ¬ p false 5 6 := fun t => c796 h h16 _x8 h15 h1 t _x20
  have h19 : ¬ p false 0 5 := fun t => c82 h t _x2 h15 _x8 h16 h8
  have h20 : ¬ p false 0 3 := fun t => c104 h t _x2 h1 h8 h16 _x8
  exact c1120 h _x1 h20 h4 h19 h17 _x15 h9 h18
theorem c17179 (_x3 : p false 0 3) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c768 h _x9 h0 _x14 _x17 t _x20
  have h2 : ¬ p false 1 6 := fun t => c17151 h _x3 _x17 _x9 t _x19 _x10 _x2 _x20 _x15 _x6 _x4
  have h3 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 _x10 _x17
  have h4 : ¬ p false 3 4 := fun t => c100 h _x3 _x2 _x14 _x10 _x9 t
  exact c1821 h _x4 h3 h4 _x19 _x6 h2 _x15 h1
theorem c17180 (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c17178 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h4 : ¬ p false 0 3 := fun t => c17179 h t _x9 _x17 _x19 h3 h2 _x2 _x20 _x15 _x6 h1
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p false 3 6 := fun t => c768 h _x9 h0 h2 _x17 t _x20
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p false 2 4 := fun t => c17172 h t _x11 h4 _x9 _x17 h6 _x2 _x20 _x15 _x8 _x1
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c1821 h h1 h10 t _x19 _x6 _x11 _x15 h6)
  have h13 : ¬ p true 0 5 := fun t => c699 h t h5 h7 h9 h11 h8
  have h14 : ¬ p false 0 5 := fun t => c74 h t _x2 h0 _x9 h12 _x17
  exact c5 h h14 h13
theorem c17181 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c17178 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h6 : ¬ p false 3 6 := fun t => c768 h _x9 h0 h3 _x17 t _x20
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c17179 h t _x9 _x17 _x19 h2 h3 _x2 _x20 _x15 _x6 h5
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c17180 h t _x9 _x17 _x19 _x2 _x20 _x15 _x6 _x8 _x1)
  have h11 : ¬ p false 3 4 := fun t => c766 h h10 h0 h3 _x17 t _x20
  have h12 : ¬ p false 2 4 := fun t => c810 h h10 _x8 _x17 h3 t _x20
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1818 h h5 h12 h11 _x19 _x6 _x15 h6 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : ¬ p false 0 5 := fun t => c432 h t _x2 h0 _x9 _x20 h13
  have h16 : ¬ p true 0 5 := fun t => c699 h t h9 h7 h4 h14 h1
  exact c5 h h15 h16
theorem c17182 (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c822 h _x10 _x8 _x18 _x20 t _x14
  have h2 : ¬ p false 5 6 := fun t => c316 h _x3 _x2 h0 _x10 t _x18
  exact c1830 h _x4 _x9 h1 _x19 _x6 _x11 _x15 h2
theorem c17183 (_x11 : ¬ p false 1 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 1 4 := fun t => c17181 h t _x17 _x19 _x2 _x20 _x15 _x6 _x8 _x1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c399 h h1 h2 h6 h3 t h4
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c17178 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h10 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h12 : ¬ p false 3 6 := fun t => c17182 h t _x11 _x3 h5 _x19 h8 h9 _x2 _x20 _x15 _x6 h10 _x8
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c1831 h h10 h5 t _x19 _x6 _x11 _x15 h12)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c1826 h h10 h5 t _x19 _x6 _x11 _x15 h12)
  have h16 : ¬ p true 3 5 := fun t => c519 h h1 h2 h6 h3 t h13
  have h17 : ¬ p false 5 6 := fun t => c764 h _x8 h0 h14 _x20 t _x17
  have h18 : ¬ p false 0 5 := fun t => c124 h t _x3 h15 h14 h0 h8
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h18 t)
  have h21 : ¬ p true 1 2 := fun t => c393 h h11 h2 t h4 h19 h3
  have h22 : ¬ p true 0 2 := fun t => c401 h t h2 h6 h3 h19 h4
  have h23 : ¬ p true 3 4 := fun t => c517 h h20 h2 h6 t h13 h19
  have h24 : ¬ p true 1 3 := fun t => c513 h h11 h2 t h13 h19 h3
  have h25 : ¬ p true 2 4 := fun t => c397 h h20 h2 h6 t h4 h19
  have h26 : ¬ p true 0 3 := fun t => c521 h t h2 h6 h3 h19 h13
  exact c1461 h h22 h21 h25 h7 h26 h24 h23 h16
theorem c17184 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c17178 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h3 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c17183 h t _x3 _x17 _x19 _x2 _x20 _x15 _x6 _x8 _x1)
  have h5 : ¬ p false 3 4 := fun t => c766 h h4 h0 h2 _x17 t _x20
  have h6 : ¬ p false 2 4 := fun t => c810 h h4 _x8 _x17 h2 t _x20
  have h7 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 h2 h1 h4 t
  have h8 : ¬ p false 5 6 := fun t => c320 h _x3 _x2 h0 h4 t _x17
  exact c1818 h h3 h6 h5 _x19 _x6 _x15 h7 h8
theorem c17185 (_x18 : p false 3 6) (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 2 4 := fun t => c822 h _x10 _x8 _x18 _x20 t _x14
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c1830 h _x4 _x9 h4 _x19 _x6 _x11 _x15 t)
  have h7 : ¬ p true 0 5 := fun t => c419 h t _x22 h1 h3 h5 h2
  have h8 : ¬ p false 0 5 := fun t => c312 h t _x2 h0 _x8 _x18 h6
  exact c5 h h8 h7
theorem c17186 (_x11 : ¬ p false 1 6) (_x24 : p true 0 3) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 3 6 := fun t => c17185 h t _x11 _x9 _x19 _x10 _x14 _x2 _x20 _x15 _x6 _x4 _x8 _x22
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c1831 h _x4 _x9 t _x19 _x6 _x11 _x15 h3)
  have h6 : ¬ p true 5 6 := fun t => c521 h _x24 _x22 h1 h2 t h4
  have h7 : ¬ p false 5 6 := fun t => c764 h _x8 h0 h5 _x20 t _x17
  exact c21 h h7 h6
theorem c17187 (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c17178 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 1 4 := fun t => c17181 h t _x17 _x19 _x2 _x20 _x15 _x6 _x8 _x1
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 0 3 := fun t => c17184 h t _x17 _x19 _x2 _x20 _x15 _x6 _x8 _x1
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c17186 h t h9 h6 _x17 _x19 h1 h2 _x2 _x20 _x15 _x6 h4 _x8 h5)
  have h11 : ¬ p false 3 4 := fun t => c766 h h10 h0 h2 _x17 t _x20
  have h12 : ¬ p false 2 4 := fun t => c810 h h10 _x8 _x17 h2 t _x20
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c1021 h _x1 h8 t _x6 h6 h12 h11 _x19)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : ¬ p false 3 6 := fun t => c318 h h13 _x2 h0 h10 t _x17
  have h16 : ¬ p true 3 6 := fun t => c169 h h9 h5 h7 h14 h3 t
  exact c18 h h15 h16
theorem c17188 (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p false 3 5 := fun t => c17187 h t _x19 _x2 _x20 _x15 _x6 _x8 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c725 h h2 h3 h1 h5 t h0
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p true 1 3 := fun t => c6727 h h4 _x6 t
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c17178 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h11 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p false 3 6 := fun t => c848 h h9 _x9 _x20 t h7 h10
  have h14 : ¬ p false 5 6 := fun t => c796 h _x9 _x8 h7 h10 t _x20
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h17 : ¬ p true 1 4 := fun t => c519 h h2 h12 t h1 h5 h15
  have h18 : ¬ p true 1 6 := fun t => c541 h h3 h12 t h15 h5 h1
  have h19 : ¬ p true 0 2 := fun t => c661 h h3 t h0 h15 h5 h1
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : ¬ p false 3 4 := fun t => c850 h h20 h9 h10 h7 t _x20
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c1818 h h11 t h21 _x19 _x6 _x15 h13 h14)
  have h24 : ¬ p true 2 5 := fun t => c719 h h2 h3 h22 h5 t h0
  have h25 : ¬ p true 1 5 := fun t => c535 h h3 h12 t h16 h15 h22
  have h26 : ¬ p false 0 3 := fun t => c216 h t _x2 h23 _x20 h20 _x8
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c1191 h h8 h17 h25 h18 h19 h6 t h24)
  have h28 : p true 0 3 := Classical.byContradiction (fun t => c3 h h26 t)
  exact c695 h h2 h28 h5 h1 h27 h0
theorem c17189 (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c17178 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 3 5 := fun t => c17187 h t _x19 _x2 _x20 _x15 _x6 _x8 _x1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c17188 h t _x19 _x2 _x20 _x15 _x6 _x8 _x1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c519 h h3 h5 h10 h6 h8 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p true 0 3 := fun t => c16814 h _x20 h12 t h2 _x8 h8 h3 h0 h1
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c17185 h h12 t h9 _x19 h0 h1 _x2 _x20 _x15 _x6 h4 _x8 h5)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  exact c332 h h15 _x2 h1 h0 h14 h12
theorem c17190 (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c76 h t _x2 h0 _x9 _x19 _x17
  have h2 : ¬ p false 3 6 := fun t => c772 h _x8 h0 _x14 _x19 _x20 t
  have h3 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h4 : ¬ p true 3 4 := fun t => c17158 h _x11 t _x9 h1 _x17 _x10 _x2 _x20 _x15 _x8 _x1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c776 h _x8 h0 _x14 t _x20 h5
  have h7 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 h5 _x19
  exact c1120 h _x1 h1 h3 h7 _x11 _x15 h2 h6
theorem c17191 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c772 h _x8 h0 _x14 _x19 _x20 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 0 3 := fun t => c76 h t _x2 h0 _x9 _x19 _x17
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c17190 h t _x9 _x17 _x19 _x10 _x14 _x2 _x20 _x15 _x8 _x1)
  have h9 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 h8 _x20 _x19
  have h10 : ¬ p false 2 3 := fun t => c746 h h8 h0 t _x17 _x19 _x20
  have h11 : ¬ p false 3 4 := fun t => c766 h h8 h0 _x14 _x17 t _x20
  have h12 : ¬ p false 2 4 := fun t => c810 h h8 _x8 _x17 _x14 t _x20
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h17 : ¬ p true 1 3 := fun t => c10284 h h13 t
  have h18 : ¬ p true 3 5 := fun t => c737 h _x27 h13 t h15 h16 h3
  have h19 : ¬ p true 4 5 := fun t => c699 h h13 h7 h2 h3 h16 t
  have h20 : ¬ p true 5 6 := fun t => c685 h h13 h7 h15 h16 h3 t
  have h21 : ¬ p true 2 5 := fun t => c721 h h13 h4 h15 h2 h3 t
  have h22 : ¬ p true 1 4 := fun t => c171 h _x27 h5 t h15 h14 h3
  have h23 : ¬ p true 1 6 := fun t => c179 h h4 h5 t h3 h14 h15
  have h24 : ¬ p true 1 2 := fun t => c151 h h4 h5 t h3 h2 h15
  exact c1337 h h24 h17 h22 h23 h21 h18 h19 h20
theorem c17192 (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t _x19 _x10 _x8
  have h2 : ¬ p false 3 4 := fun t => c80 h _x3 _x2 h0 _x10 _x19 t
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1836 h _x4 _x9 h1 h2 _x6 t _x15 _x18)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c1833 h _x4 _x9 h1 h2 _x6 _x15 _x18 t)
  exact c320 h _x3 _x2 h0 h3 h4 _x17
theorem c17193 (_x17 : p false 3 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c17189 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h3 : ¬ p false 3 6 := fun t => c772 h _x8 h0 h1 h2 _x20 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c17178 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 1 4 := fun t => c17191 h t _x17 h2 h5 h1 _x2 _x20 _x15 h7 _x8 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p false 0 3 := fun t => c17192 h t h11 _x17 h3 h2 h5 _x2 _x15 _x6 h8 _x8
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 2 4 := fun t => c169 h h14 h10 h12 t h6 h4
  have h16 : ¬ p true 1 2 := fun t => c249 h h9 h14 h4 h6 t h12
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : ¬ p false 1 6 := fun t => c810 h t _x8 _x17 h1 h17 _x20
  have h19 : ¬ p false 5 6 := fun t => c764 h _x8 h0 h17 _x20 t _x17
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c1120 h _x1 h13 h8 t h18 _x15 h3 h19)
  have h23 : ¬ p true 2 3 := fun t => c241 h h9 h14 t h6 h20 h12
  have h24 : ¬ p true 3 5 := fun t => c577 h h9 h14 t h21 h20 h12
  have h25 : ¬ p true 4 5 := fun t => c521 h h14 h10 h12 t h21 h4
  have h26 : ¬ p true 1 5 := fun t => c585 h h9 h14 h4 h21 t h12
  have h27 : ¬ p false 3 4 := fun t => c70 h h22 _x2 h0 _x8 t h2
  have h28 : p true 3 4 := Classical.byContradiction (fun t => c16 h h27 t)
  have h29 : ¬ p true 0 2 := fun t => c173 h t h10 h12 h28 h4 h6
  have h30 : ¬ p true 0 5 := fun t => c565 h t h14 h28 h12 h20 h21
  exact c1561 h h29 h16 h23 h15 h30 h26 h24 h25
theorem c17194 (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c772 h _x8 h0 _x14 _x19 _x20 t
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : ¬ p false 5 6 := fun t => c776 h _x8 h0 _x14 t _x20 _x16
  have h4 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 _x16 _x19
  exact c1120 h _x1 _x3 h2 h4 _x11 _x15 h1 h3
theorem c17195 (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 3 := fun t => c104 h t _x2 _x14 _x19 _x9 _x8
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p false 3 4 := fun t => c17194 h t _x11 h0 _x19 _x14 _x2 _x20 _x15 _x8 _x1
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c179 h h2 h3 h4 h1 t h6
  have h8 : ¬ p true 5 6 := fun t => c547 h h2 h3 h4 t _x38 h6
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  exact c796 h _x9 _x8 h9 _x14 h10 _x20
theorem c17196 (_x11 : p false 1 6) (_x17 : ¬ p false 3 5) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c6727 h _x17 _x6 t
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 3 6 := fun t => c772 h _x8 h0 _x14 _x19 _x20 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 0 5 := fun t => c438 h t _x2 h0 _x11 _x20 _x19
  have h10 : ¬ p false 2 3 := fun t => c794 h _x11 _x8 t _x14 _x19 _x20
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c13305 h h9 h6 h3 t _x11 _x19 _x14 _x20 _x6 _x17)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : ¬ p true 1 2 := fun t => c271 h h11 h8 t _x36 h4 h2
  have h15 : ¬ p true 2 4 := fun t => c713 h h11 h7 t _x36 h4 h2
  have h16 : ¬ p false 5 6 := fun t => c776 h _x8 h0 _x14 t _x20 h12
  have h17 : ¬ p true 4 5 := fun t => c725 h h5 h7 t h2 h13 _x36
  have h18 : ¬ p true 1 5 := fun t => c291 h h5 h8 t h2 h13 _x36
  have h19 : ¬ p true 1 6 := fun t => c299 h h11 h8 t _x36 h13 h2
  have h20 : ¬ p true 4 6 := fun t => c727 h h11 h7 t _x36 h13 h2
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c1287 h h14 h1 h18 h19 h15 t h17 h20)
  exact c717 h h11 h7 h22 h13 _x36 h21
theorem c17197 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c17163 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c17178 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c17189 h t _x2 _x20 _x15 _x6 _x8 _x1)
  have h8 : ¬ p false 3 6 := fun t => c772 h _x8 h0 h5 h7 _x20 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p false 3 5 := fun t => c17193 h t _x2 _x20 _x15 _x6 _x8 _x1
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p false 1 6 := fun t => c17196 h t h10 h7 h5 _x2 _x20 h1 _x6 _x8 _x1
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 1 4 := fun t => c17195 h h12 t h11 h7 h5 _x2 _x20 _x15 _x8 _x1
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c593 h t h3 h15 h13 h9 h11
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c70 h h17 _x2 h0 _x8 t h7
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c1836 h h2 h14 t h18 _x6 h12 _x15 h8)
  have h21 : ¬ p true 2 3 := fun t => c179 h h3 h4 h13 h1 t h19
  have h22 : ¬ p true 5 6 := fun t => c547 h h3 h4 h13 t h11 h19
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  exact c792 h h6 _x8 h23 h20 _x20 h24
theorem c17198 (_x10 : ¬ p false 1 5) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c1074 h _x1 _x2 h3 _x6 _x10 _x14 _x19 t)
  have h7 : ¬ p true 2 4 := fun t => c411 h h2 h4 h5 h1 t _x36
  have h8 : ¬ p false 2 4 := fun t => c764 h _x8 h0 t _x20 h6 _x17
  exact c13 h h8 h7
theorem c17199 (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 5 := fun t => c661 h _x25 _x23 _x36 _x39 t _x40
  have h1 : ¬ p true 0 3 := fun t => c701 h _x25 t _x39 _x36 _x35 _x40
  have h2 : ¬ p true 2 3 := fun t => c723 h _x27 _x25 _x40 _x35 t _x39
  exact c16308 h h2 _x26 h0 _x30 h1 _x31 _x32 _x34 _x27 _x28 _x35
theorem c17200 (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 4 := fun t => c687 h _x27 _x24 t _x40 _x35 _x36
  have h1 : ¬ p true 2 3 := fun t => c681 h _x25 _x24 t _x36 _x42 _x40
  exact c1237 h _x28 _x30 _x31 _x32 h1 h0 _x38 _x39
theorem c17201 (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 0 3 := fun t => c17200 h t _x38 _x39 _x28 _x42 _x31 _x30 _x32 _x35 _x40 _x36 _x27 _x25
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1238 h _x28 _x30 _x31 _x32 h0 t _x38 _x39)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c1239 h _x28 _x30 _x31 _x32 h0 t _x38 _x39)
  exact c623 h _x27 _x23 h2 h1 _x40 _x42
theorem c17202 (_x18 : p false 3 6) (_x3 : p false 0 3) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 1 4 := fun t => c399 h h1 h2 t _x40 h4 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : ¬ p true 1 6 := fun t => c421 h h7 h2 t h3 h4 _x40
  have h9 : ¬ p false 2 4 := fun t => c762 h _x10 h0 t _x20 _x18 _x17
  have h10 : ¬ p false 0 5 := fun t => c582 h t _x3 _x18 _x20 h6 _x10
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c917 h _x1 _x4 h10 _x6 t h9 _x14 _x15)
  have h14 : ¬ p true 1 5 := fun t => c411 h h1 h2 t _x40 h11 h3
  have h15 : ¬ p false 5 6 := fun t => c748 h h6 h0 h13 _x17 t _x20
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c393 h h7 h2 t h3 h16 _x40
  have h18 : ¬ p true 3 6 := fun t => c17199 h t h17 h14 h12 h11 h5 h8 h4 _x40 _x23 h3 h1 h7
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17201 h t h18 h17 h16 h14 h5 h8 h4 _x40 _x23 h3 h1 h7)
  have h20 : ¬ p true 0 3 := fun t => c695 h h1 t h19 _x40 h11 h3
  have h21 : ¬ p true 2 3 := fun t => c725 h h1 h7 _x40 h19 t h3
  have h22 : ¬ p true 3 4 := fun t => c719 h h1 h7 t h19 h4 h3
  exact c1240 h h17 h5 h14 h8 h20 h21 h22 h18
theorem c17203 (_x3 : p false 0 3) (_x10 : p false 1 5) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 1 4 := fun t => c399 h h1 h2 t _x40 h4 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : ¬ p true 1 6 := fun t => c421 h h7 h2 t h3 h4 _x40
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c17202 h t _x3 _x10 _x17 _x14 _x40 _x23 _x20 _x15 _x6 _x4 _x1
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c661 h h7 _x23 h3 h11 t _x40
  have h13 : ¬ p true 0 3 := fun t => c701 h h7 t h11 h3 h4 _x40
  have h14 : ¬ p true 2 3 := fun t => c723 h h1 h7 _x40 h4 t h11
  have h15 : ¬ p true 3 4 := fun t => c651 h h1 _x23 h4 _x40 t h11
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h18 : ¬ p false 5 6 := fun t => c748 h h6 h0 h16 _x17 t _x20
  have h19 : ¬ p false 2 4 := fun t => c854 h h9 _x10 _x17 h16 t _x20
  have h20 : ¬ p false 0 5 := fun t => c568 h t _x3 h17 _x20 h9 _x10
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h23 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h24 : ¬ p true 1 2 := fun t => c393 h h7 h2 t h3 h21 _x40
  have h25 : ¬ p true 1 5 := fun t => c415 h h7 h2 t h21 h3 h22
  exact c16308 h h14 h23 h12 h5 h13 h25 h8 h22 h1 h24 h4
theorem c17204 (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 1 4 := fun t => c399 h h1 h2 t h3 h5 h4
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : ¬ p true 1 6 := fun t => c421 h h8 h2 t h4 h5 h3
  have h10 : ¬ p false 0 2 := fun t => c17197 h t _x20 _x15 _x6 _x8 _x1
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c17198 h t _x17 _x14 _x19 h10 _x20 h4 _x6 _x8 _x1)
  have h14 : ¬ p false 0 3 := fun t => c17203 h t h13 _x17 _x14 h3 h11 _x20 _x15 _x6 h12 _x1
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c701 h h8 h15 t h4 h5 h3
  have h17 : ¬ p true 3 4 := fun t => c687 h h1 h15 t h3 h5 h4
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h20 : ¬ p false 2 4 := fun t => c762 h h13 h0 t _x20 h18 _x17
  have h21 : ¬ p true 1 5 := fun t => c16932 h _x17 t _x6 h18 h19 _x14 h13 _x15 _x1
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c927 h _x1 h14 h12 _x6 t h20 _x14 _x15)
  have h24 : ¬ p true 3 5 := fun t => c695 h h1 h15 t h3 h22 h4
  have h25 : ¬ p false 5 6 := fun t => c748 h h7 h0 h23 _x17 t _x20
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h25 t)
  have h27 : ¬ p true 1 2 := fun t => c393 h h8 h2 t h4 h26 h3
  exact c17200 h h15 h24 h16 h27 h26 h21 h6 h9 h5 h3 h4 h1 h8
theorem c17205 (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 2 := fun t => c17197 h t _x20 _x15 _x6 _x8 _x1
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p false 3 5 := fun t => c17204 h t _x14 _x19 _x20 _x15 _x6 _x8 _x1
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c1076 h _x1 h2 h5 _x6 t _x14 h8 _x19)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c1072 h _x1 h2 h5 _x6 _x14 h8 _x19 t)
  have h12 : ¬ p true 2 3 := fun t => c725 h h4 h6 h1 h9 t h3
  have h13 : ¬ p true 3 4 := fun t => c719 h h4 h6 t h9 h7 h3
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  exact c744 h h10 h0 h14 h15 _x20 h11
theorem c17206 (_x31 : p true 1 5) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x40 : p true 4 5) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 2 4 := fun t => c411 h _x27 h1 _x31 _x40 t _x36
  have h3 : ¬ p true 1 6 := fun t => c461 h h0 _x23 _x36 t _x31 _x40
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  exact c810 h h5 _x8 _x17 _x14 h4 _x20
theorem c17207 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c768 h _x9 h0 _x14 _x17 t _x20
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : ¬ p false 1 6 := fun t => c810 h t _x8 _x17 _x14 _x13 _x20
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c1135 h _x1 _x2 t h2 h3 _x15 h1 _x21)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c1125 h _x1 _x2 h2 t h3 _x15 h1 _x21)
  exact c110 h h5 h4 _x8 _x9 _x13 _x14
theorem c17208 (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17205 h t _x19 _x20 _x15 _x6 _x8 _x1)
  have h2 : ¬ p false 3 6 := fun t => c768 h _x9 h0 h1 _x17 t _x20
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 2 := fun t => c17197 h t _x20 _x15 _x6 _x8 _x1
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p false 2 4 := fun t => c17207 h t _x21 _x9 _x17 h1 h4 _x20 _x15 _x8 _x1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c1818 h h6 h9 t _x19 _x6 _x15 h2 _x21)
  have h12 : ¬ p true 1 6 := fun t => c429 h h5 h7 t h8 h3 h10
  have h13 : ¬ p false 1 6 := fun t => c766 h t h0 h1 _x17 h11 _x20
  exact c11 h h13 h12
theorem c17209 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17205 h t _x19 _x20 _x15 _x6 _x8 _x1)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c17197 h t _x20 _x15 _x6 _x8 _x1
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 3 6 := fun t => c768 h _x9 h0 h1 _x17 t _x20
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c661 h h7 h4 h5 h10 t h2
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c17208 h t _x9 _x17 _x19 _x20 _x15 _x6 _x8 _x1)
  have h13 : ¬ p false 3 4 := fun t => c776 h _x8 h0 h1 h12 _x20 t
  have h14 : ¬ p false 2 4 := fun t => c764 h _x8 h0 t _x20 h12 _x17
  have h15 : ¬ p false 2 3 := fun t => c748 h _x9 h0 t _x17 h12 _x20
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h19 : ¬ p true 1 3 := fun t => c159 h h6 h8 t h16 h17 h5
  have h20 : ¬ p true 1 2 := fun t => c151 h h7 h8 t h5 h10 h16
  have h21 : ¬ p true 1 4 := fun t => c173 h h4 h8 t h16 h10 h5
  have h22 : ¬ p true 2 5 := fun t => c651 h h6 h4 t h2 h16 h10
  have h23 : ¬ p true 1 6 := fun t => c185 h h4 h8 t h10 h16 h17
  have h24 : ¬ p true 0 5 := fun t => c659 h t h4 h5 h10 h16 h2
  have h25 : ¬ p true 5 6 := fun t => c633 h h7 h4 h18 h10 t h2
  exact c1340 h h20 h19 h21 h23 h24 h22 h11 h25
theorem c17210 (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c17205 h t _x19 _x20 _x15 _x6 _x8 _x1)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c17197 h t _x20 _x15 _x6 _x8 _x1
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 1 5 := fun t => c17206 h t _x17 h1 h2 h4 _x20 h5 h6 _x8 _x1
  have h9 : ¬ p false 1 4 := fun t => c17209 h t _x17 _x19 _x20 _x15 _x6 _x8 _x1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c401 h h4 h7 h10 h2 t h5
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c776 h _x8 h0 h1 h12 _x20 t
  have h14 : ¬ p false 2 4 := fun t => c764 h _x8 h0 t _x20 h12 _x17
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c1031 h _x1 h3 t _x6 h9 h14 h13 _x19)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1026 h _x1 h3 t _x6 h9 h14 h13 _x19)
  have h19 : ¬ p true 1 3 := fun t => c159 h h6 h7 t h15 h16 h5
  have h20 : ¬ p true 3 6 := fun t => c173 h h4 h7 h10 h15 t h5
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c366 h h18 h17 h21 t h0 h1
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p true 0 5 := fun t => c459 h t h4 h5 h23 h10 h2
  have h25 : ¬ p true 0 3 := fun t => c221 h t h4 h5 h23 h10 h15
  exact c15114 h h23 h8 h24 h25 h11 h20 h4 h2 h6 h10 h15 h19
theorem c17211 (_x9 : p false 1 4) (_x12 : p false 2 3) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h1 : ¬ p false 1 5 := fun t => c848 h t _x9 _x20 _x18 _x12 _x14
  have h2 : ¬ p false 5 6 := fun t => c796 h _x9 _x8 _x12 _x14 t _x20
  exact c1073 h _x1 _x2 h0 _x6 h1 _x17 _x19 h2
theorem c17212 (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c17197 h t _x20 _x15 _x6 _x8 _x1
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c17205 h t _x19 _x20 _x15 _x6 _x8 _x1)
  have h9 : ¬ p false 3 5 := fun t => c17210 h t _x19 _x20 _x15 _x6 _x8 _x1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c6727 h h9 _x6 t
  have h12 : ¬ p true 3 6 := fun t => c661 h h5 h2 h3 t h10 h7
  have h13 : ¬ p true 2 3 := fun t => c725 h h4 h5 h7 h10 t h3
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : ¬ p false 1 4 := fun t => c17211 h t h15 h14 h9 h8 _x19 h1 _x20 _x6 _x8 _x1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c399 h h4 h6 h17 h7 t h3
  have h19 : ¬ p true 5 6 := fun t => c401 h h2 h6 h17 h7 t h3
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c776 h _x8 h0 h8 h20 _x20 t
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 1 5 := fun t => c16908 h h10 h2 h4 h22 t h3 _x1
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h25 : ¬ p false 2 4 := fun t => c822 h h24 _x8 h14 _x20 t h8
  have h26 : ¬ p true 0 3 := fun t => c16814 h _x20 h14 t h3 _x8 h10 h4 h24 h8
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h25 t)
  have h28 : p true 0 5 := Classical.byContradiction (fun t => c1705 h h26 h11 h13 h12 t h23 h18 h19)
  exact c737 h h4 h28 h10 h22 h27 h3
theorem c17213 (_x18 : p false 3 6) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 1 5 := fun t => c762 h t h0 _x13 _x20 _x18 _x17
  have h4 : ¬ p false 1 6 := fun t => c758 h t h0 _x13 _x19 _x17 _x18
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : ¬ p true 2 4 := fun t => c415 h h1 h2 h5 _x42 _x36 t
  have h8 : ¬ p true 4 6 := fun t => c409 h h1 h2 h5 _x35 _x36 t
  have h9 : ¬ p true 1 4 := fun t => c471 h _x27 h1 t h5 _x35 _x36
  have h10 : ¬ p true 4 5 := fun t => c17146 h t _x18 _x17 _x19 h5 _x35 _x36 _x27 _x1
  have h11 : ¬ p true 0 3 := fun t => c17147 h h6 h10 t h5 _x35 _x36 _x27 _x1
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c106 h t h12 _x8 h0 _x13 _x19
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c10284 h h14 t
  have h16 : ¬ p true 3 6 := fun t => c16885 h t h7 h6 h14 h10 h9 h8 _x35 _x23 h15 h5 _x36 h2
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c16886 h t h16 h7 _x42 h10 h9 h8 h15 h5 _x36 h2)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c1652 h h11 h15 t h16 h9 h7 h10 h8)
  exact c291 h _x27 h2 h5 h17 h18 _x36
theorem c17214 (_x40 : p true 4 5) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 1 6 := fun t => c421 h h1 h2 t _x36 _x35 _x40
  have h4 : ¬ p true 2 3 := fun t => c723 h _x27 h1 _x40 _x35 t _x39
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  exact c746 h h5 h0 h6 _x17 _x19 _x20
theorem c17215 (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 1 3 := fun t => c285 h _x23 h0 t _x39 _x42 _x35
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : ¬ p true 2 4 := fun t => c415 h h2 h0 _x31 _x42 _x36 t
  have h4 : ¬ p true 4 6 := fun t => c409 h h2 h0 _x31 _x35 _x36 t
  have h5 : ¬ p true 1 4 := fun t => c471 h _x27 h2 t _x31 _x35 _x36
  have h6 : ¬ p true 3 5 := fun t => c293 h _x23 h0 _x31 t _x39 _x36
  have h7 : ¬ p true 0 3 := fun t => c289 h t h0 _x31 _x35 _x36 _x39
  have h8 : ¬ p true 2 3 := fun t => c287 h _x27 h0 _x31 _x35 t _x39
  exact c1657 h h7 h1 h8 h6 h5 h3 _x40 h4
theorem c17216 (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c1135 h _x1 _x2 t h1 _x11 _x15 _x18 _x21)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c1125 h _x1 _x2 h1 t _x11 _x15 _x18 _x21)
  exact c106 h h3 h2 _x8 h0 _x13 _x19
theorem c17217 (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x33 : p true 2 3) (_x11 : p false 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 1 2 := fun t => c16151 h _x13 _x26 _x11 _x20 _x17 h0 t _x8 h2
  have h4 : ¬ p true 1 6 := fun t => c303 h _x26 h2 t _x39 _x33 _x35
  have h5 : ¬ p true 4 6 := fun t => c729 h _x26 h1 t _x39 _x33 _x35
  exact c1287 h h3 _x29 _x31 h4 _x34 _x37 _x40 h5
theorem c17218 (_x34 : ¬ p true 2 4) (_x11 : p false 1 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x39 : p true 3 6) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c746 h _x11 h0 t _x17 _x19 _x20
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 0 5 := fun t => c17217 h t _x34 h2 _x11 _x31 _x40 _x37 _x29 _x39 _x13 _x17 _x35 _x20 _x8 _x1
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c558 h h6 t _x8 _x11 _x20 _x19
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c269 h h8 h4 t _x35 _x42 _x39
  have h10 : ¬ p true 1 6 := fun t => c307 h h8 h4 t _x42 _x35 h2
  have h11 : ¬ p true 4 6 := fun t => c677 h h3 h8 h2 _x35 _x42 t
  exact c1287 h h9 _x29 _x31 h10 _x34 _x37 _x40 h11
theorem c17219 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 6 := fun t => c17213 h t _x13 h1 _x17 _x35 _x19 h2 _x20 h3 _x27 _x8 _x1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c285 h h2 h5 t h7 h1 _x35
  have h9 : ¬ p true 3 4 := fun t => c655 h h4 h2 _x35 h1 h7 t
  have h10 : ¬ p true 4 5 := fun t => c17214 h t h7 _x17 _x35 _x19 _x20 h3 _x27 _x1
  have h11 : ¬ p true 1 5 := fun t => c17215 h t h10 h7 h1 _x35 h2 h3 _x27 _x1
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c17216 h t h6 _x13 _x21 _x19 _x2 _x15 _x8 _x1)
  have h13 : ¬ p false 2 3 := fun t => c746 h h12 h0 t _x17 _x19 _x20
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c17218 h t h12 h11 h10 h9 h8 h7 _x13 h1 _x17 _x35 _x19 _x20 _x8 _x1)
  have h16 : ¬ p true 0 5 := fun t => c709 h t h4 h15 h14 h7 h1
  have h17 : ¬ p true 0 3 := fun t => c705 h h4 t h7 h1 _x35 h15
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  exact c558 h h18 h19 _x8 h12 _x20 _x19
theorem c17220 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c17212 h t _x20 _x15 _x6 _x8 _x1)
  have h3 : ¬ p false 0 2 := fun t => c17197 h t _x20 _x15 _x6 _x8 _x1
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p false 2 4 := fun t => c17219 h t _x21 _x17 h1 h2 h3 _x20 _x15 h4 _x8 _x1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c427 h h6 h7 t h8 h1 h10
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c746 h h12 h0 t _x17 h2 _x20
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c917 h _x1 h5 t _x6 h13 h9 _x14 _x15)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c927 h _x1 t h5 _x6 h13 h9 _x14 _x15)
  exact c558 h h14 h15 _x8 h12 _x20 h2
theorem c17221 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c17220 h t _x17 _x14 _x20 _x15 _x6 _x8 _x1)
  have h2 : ¬ p false 2 4 := fun t => c764 h _x8 h0 t _x20 h1 _x17
  have h3 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h4 : ¬ p false 2 3 := fun t => c748 h _x9 h0 t _x17 h1 _x20
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c917 h _x1 h3 t _x6 h4 h2 _x14 _x15)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c927 h _x1 t h3 _x6 h4 h2 _x14 _x15)
  exact c552 h h5 h6 _x8 _x9 _x20 h1
theorem c17222 (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c17220 h t _x17 _x14 _x20 _x15 _x6 _x8 _x1)
  have h2 : ¬ p false 2 4 := fun t => c764 h _x8 h0 t _x20 h1 _x17
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p false 1 4 := fun t => c17221 h t _x17 _x14 _x20 _x15 _x6 _x8 _x1
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c395 h h4 h5 h8 h3 h6 t
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p true 1 5 := fun t => c471 h h4 h10 h8 t h6 h11
  have h13 : ¬ p true 4 5 := fun t => c399 h h4 h5 h8 t h6 h11
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c17212 h t _x20 _x15 _x6 _x8 _x1)
  have h15 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c917 h _x1 h15 t _x6 _x12 h2 _x14 _x15)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c927 h _x1 t h15 _x6 _x12 h2 _x14 _x15)
  have h19 : ¬ p true 3 6 := fun t => c167 h h4 h5 h8 h3 h16 t
  have h20 : ¬ p true 1 3 := fun t => c253 h h4 h10 h8 t h16 h11
  have h21 : ¬ p true 3 4 := fun t => c171 h h4 h5 h8 t h16 h11
  have h22 : ¬ p false 1 6 := fun t => c558 h h17 h18 _x8 t _x20 h14
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p true 0 3 := fun t => c239 h h4 t h16 h3 h8 h23
  have h25 : ¬ p true 0 5 := fun t => c473 h t h10 h8 h23 h11 h6
  exact c1699 h h24 h20 h21 h19 h25 h12 h13 h9
theorem c17223 (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c17212 h t _x20 _x15 _x6 _x8 _x1)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c17220 h t _x17 _x14 _x20 _x15 _x6 _x8 _x1)
  have h8 : ¬ p false 2 4 := fun t => c764 h _x8 h0 t _x20 h7 _x17
  have h9 : ¬ p false 1 4 := fun t => c17221 h t _x17 _x14 _x20 _x15 _x6 _x8 _x1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c471 h h4 h6 h10 t h1 h3
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c17222 h t _x17 _x14 _x20 _x15 _x6 _x8 _x1)
  have h14 : ¬ p false 3 6 := fun t => c750 h h12 h0 h13 t _x20 h2
  have h15 : ¬ p false 1 6 := fun t => c746 h t h0 h13 _x17 h2 _x20
  have h16 : ¬ p false 3 4 := fun t => c744 h h12 h0 h13 t _x20 h7
  exact c1836 h h5 h9 h8 h16 _x6 h15 _x15 h14
theorem c17224 (_x33 : p true 2 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : ¬ p true 3 4 := fun t => c719 h _x27 h0 t _x38 _x35 _x36
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 4 5 := fun t => c725 h _x27 h0 t _x38 _x33 _x36
  have h4 : ¬ p true 1 5 := fun t => c291 h _x27 h2 t _x38 _x33 _x36
  have h5 : ¬ p true 2 4 := fun t => c707 h _x27 h0 t _x33 _x38 _x42
  have h6 : ¬ p true 1 2 := fun t => c263 h _x27 h2 t _x33 _x38 _x42
  have h7 : ¬ p true 4 6 := fun t => c629 h h0 _x23 _x33 _x38 _x42 t
  have h8 : ¬ p true 1 6 := fun t => c309 h _x23 h2 t _x42 _x38 _x33
  exact c2440 h h8 h4 h6 h7 h3 _x36 _x38 h1 h5 _x35 _x27
theorem c17225 (_x39 : p true 3 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : ¬ p true 3 4 := fun t => c719 h _x27 h0 t _x38 _x35 _x36
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 4 := fun t => c711 h _x27 h0 t _x35 _x38 _x39
  have h4 : ¬ p true 4 5 := fun t => c661 h h0 _x23 _x36 _x39 _x38 t
  have h5 : ¬ p true 1 2 := fun t => c267 h _x27 h2 t _x35 _x38 _x39
  have h6 : ¬ p true 1 5 := fun t => c293 h _x23 h2 t _x38 _x39 _x36
  have h7 : ¬ p true 4 6 := fun t => c649 h h0 _x23 _x35 _x38 _x39 t
  have h8 : ¬ p true 1 6 := fun t => c305 h _x23 h2 t _x39 _x38 _x35
  exact c2440 h h8 h6 h5 h7 h4 _x36 _x38 h1 h3 _x35 _x27
theorem c17226 (_x21 : ¬ p false 5 6) (_x17 : ¬ p false 3 5) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 3 6 := fun t => c17225 h t h4 h3 h2 _x36 h1 _x1
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c1075 h _x1 _x2 _x4 _x6 t _x14 _x17 _x21)
  have h9 : ¬ p true 2 3 := fun t => c17224 h t h7 h4 h3 h2 _x36 h1 _x1
  have h10 : ¬ p false 2 3 := fun t => c750 h h8 h0 t h6 _x20 _x19
  exact c12 h h10 h9
theorem c17227 (_x40 : p true 4 5) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : ¬ p true 3 4 := fun t => c719 h _x27 h1 t _x38 _x35 _x36
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 1 6 := fun t => c421 h h1 h4 t _x36 _x35 _x40
  have h6 : ¬ p true 2 3 := fun t => c725 h _x27 h1 _x40 _x38 t _x36
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  exact c742 h h7 h0 h8 h3 _x19 _x21
theorem c17228 (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 5 := fun t => c750 h t h0 _x12 _x18 _x20 _x19
  have h2 : ¬ p false 1 6 := fun t => c742 h t h0 _x12 _x16 _x19 _x21
  have h3 : ¬ p false 1 4 := fun t => c752 h t h0 _x12 _x18 _x21 _x19
  exact c1168 h _x1 h3 h1 h2 _x2 _x13 _x14 _x15
theorem c17229 (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c17212 h t _x20 _x15 _x6 _x8 _x1)
  have h2 : ¬ p false 0 2 := fun t => c17197 h t _x20 _x15 _x6 _x8 _x1
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p false 3 5 := fun t => c17223 h t _x14 _x20 _x15 _x6 _x8 _x1
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 1 3 := fun t => c6727 h h10 _x6 t
  have h13 : ¬ p true 3 4 := fun t => c719 h h5 h7 t h11 h9 h4
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p true 3 6 := fun t => c17225 h t h11 h9 h3 h4 h5 _x1
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c17226 h t h10 _x14 h1 h2 _x20 h4 _x6 h6 _x1)
  have h18 : ¬ p false 2 4 := fun t => c760 h _x8 h0 t h1 h17 h16
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 4 5 := fun t => c17227 h t h17 h11 h9 h1 h4 h5 _x1
  have h21 : ¬ p false 2 3 := fun t => c17228 h t h18 h17 h16 h14 _x14 h1 h2 _x20 _x15 _x1
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c917 h _x1 h6 t _x6 h21 h18 _x14 _x15)
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c927 h _x1 t h6 _x6 h21 h18 _x14 _x15)
  have h25 : ¬ p true 1 5 := fun t => c291 h h5 h8 t h11 h22 h4
  have h26 : ¬ p true 5 6 := fun t => c707 h h5 h7 h19 h22 h11 t
  have h27 : ¬ p false 1 4 := fun t => c552 h h23 h24 _x8 t _x20 h17
  have h28 : p true 1 4 := Classical.byContradiction (fun t => c9 h h27 t)
  have h29 : ¬ p true 0 3 := fun t => c49 h t h8 h28 h19 h9 h11
  have h30 : ¬ p true 0 5 := fun t => c47 h t h8 h28 h19 h22 h11
  exact c1699 h h29 h12 h13 h15 h30 h25 h20 h26
theorem c17230 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c772 h _x8 h0 _x14 _x19 _x20 t
  have h2 : ¬ p false 1 6 := fun t => c810 h t _x8 _x17 _x14 _x13 _x20
  exact c17216 h h2 h1 _x13 _x21 _x19 _x2 _x15 _x8 _x1
theorem c17231 (_x35 : p true 2 5) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x17 : p false 3 5) (_x39 : p true 3 6) (_x14 : p false 2 5) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 4 := fun t => c655 h h1 _x23 _x35 _x42 _x39 t
  have h4 : ¬ p true 1 6 := fun t => c427 h h1 h2 t _x42 _x35 _x34
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  exact c766 h h6 h0 _x14 _x17 h5 _x20
theorem c17232 (_x11 : ¬ p false 1 6) (_x34 : p true 2 4) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : ¬ p true 1 3 := fun t => c163 h h3 h2 t h4 h1 _x34
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c1135 h _x1 _x2 t _x4 _x11 _x15 _x18 _x21)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c1125 h _x1 _x2 _x4 t _x11 _x15 _x18 _x21)
  have h11 : ¬ p true 4 5 := fun t => c429 h h7 h2 h8 h6 t _x34
  have h12 : ¬ p true 2 3 := fun t => c183 h h3 h2 h8 h4 t _x34
  have h13 : ¬ p true 3 4 := fun t => c185 h h7 h2 h8 h4 t _x34
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : ¬ p false 1 4 := fun t => c114 h h10 h9 h14 h0 t _x19
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c397 h t h2 h16 _x34 h1 h6
  have h18 : ¬ p true 0 3 := fun t => c169 h t h2 h16 _x34 h1 h4
  exact c14173 h h16 h17 h7 h11 _x34 h12 h18 h2 h6 _x27 h13 h5
theorem c17233 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c772 h _x8 h0 _x14 _x19 _x20 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p false 2 4 := fun t => c17230 h t _x21 _x17 _x14 _x19 _x2 _x20 _x15 _x8 _x1
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c163 h h6 h7 t h2 h4 h10
  have h12 : ¬ p true 2 5 := fun t => c17231 h t h10 h8 _x17 h2 _x14 h3 _x20 _x1
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c17232 h t h10 _x21 h1 _x19 _x2 _x15 _x27 h5 _x1)
  have h14 : ¬ p false 2 3 := fun t => c794 h h13 _x8 t _x14 _x19 _x20
  have h15 : ¬ p false 3 4 := fun t => c766 h h13 h0 _x14 _x17 t _x20
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : ¬ p true 3 5 := fun t => c707 h _x27 h6 h10 h16 t h8
  have h19 : ¬ p true 0 5 := fun t => c709 h t h6 h10 h16 h2 h8
  have h20 : ¬ p true 4 5 := fun t => c633 h h6 h3 h16 h2 h8 t
  have h21 : ¬ p true 1 4 := fun t => c167 h _x27 h7 t h10 h16 h2
  have h22 : ¬ p true 1 6 := fun t => c183 h h6 h7 t h2 h16 h10
  have h23 : ¬ p true 1 2 := fun t => c151 h h6 h7 t h4 h2 h17
  exact c1341 h h23 h11 h21 h22 h19 h12 h18 h20
theorem c17234 (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) (_x37 : p true 3 4) (_x17 : p false 3 5) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x23 : p true 0 2) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : ¬ p true 1 2 := fun t => c151 h h1 h0 t _x36 _x39 _x37
  have h3 : ¬ p true 1 4 := fun t => c173 h _x23 h0 t _x37 _x39 _x36
  have h4 : ¬ p true 3 5 := fun t => c17225 h _x39 t _x35 _x23 _x36 _x27 _x1
  have h5 : ¬ p true 4 5 := fun t => c17214 h t _x39 _x17 _x35 _x19 _x20 _x36 _x27 _x1
  have h6 : ¬ p true 5 6 := fun t => c655 h h1 _x23 _x35 t _x39 _x37
  have h7 : ¬ p true 0 5 := fun t => c721 h t h1 _x37 _x39 _x36 _x35
  exact c1338 h h2 _x29 h3 _x32 h7 h4 h5 h6
theorem c17235 (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 5 := fun t => c667 h _x25 _x23 _x36 _x42 t _x37
  have h1 : ¬ p true 0 5 := fun t => c637 h t _x23 _x34 _x37 _x39 _x42
  have h2 : ¬ p true 4 5 := fun t => c633 h _x25 _x23 _x33 _x39 _x42 t
  exact c1341 h _x28 _x29 _x30 _x32 h1 _x35 h0 h2
theorem c17236 (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 5 := fun t => c661 h _x25 _x23 _x36 _x39 t _x40
  have h1 : ¬ p true 0 5 := fun t => c739 h _x27 t _x40 _x34 _x33 _x39
  exact c1340 h _x28 _x29 _x30 _x32 h1 _x35 h0 _x42
theorem c17237 (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x32 : ¬ p true 1 6) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c17236 h t _x42 _x35 _x33 _x28 _x32 _x30 _x29 _x34 _x39 _x23 _x36 _x27 _x25
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1337 h _x28 _x29 _x30 _x32 _x35 t h0 _x42)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c1339 h _x28 _x29 _x30 _x32 t _x35 h0 _x42)
  exact c713 h h2 _x25 _x34 _x36 _x39 h1
theorem c17238 (_x17 : p false 3 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c772 h _x8 h0 _x14 _x19 _x20 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c17233 h t _x17 _x14 _x19 _x2 _x20 _x15 _x27 _x8 _x1)
  have h8 : ¬ p false 3 4 := fun t => c776 h _x8 h0 _x14 h7 _x20 t
  have h9 : ¬ p false 2 4 := fun t => c764 h _x8 h0 t _x20 h7 _x17
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : ¬ p true 1 3 := fun t => c159 h _x27 h6 t h10 h11 h4
  have h13 : ¬ p true 1 4 := fun t => c173 h h3 h6 t h10 h2 h4
  have h14 : ¬ p true 1 6 := fun t => c185 h h3 h6 t h2 h10 h11
  have h15 : ¬ p true 1 2 := fun t => c151 h h5 h6 t h4 h2 h10
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h17 : ¬ p false 2 3 := fun t => c748 h h16 h0 t _x17 h7 _x20
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c17234 h t h14 h12 h10 _x17 h2 _x19 h3 _x20 h4 _x27 _x1
  have h20 : ¬ p true 5 6 := fun t => c17235 h t h19 h18 h15 h14 h13 h12 h11 h10 h2 h3 h4 h5
  exact c17237 h h20 h19 h5 h18 h15 h14 h13 h12 h11 h2 h3 h4 _x27
theorem c17239 (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 2 := fun t => c263 h _x27 h1 t _x33 _x38 _x42
  have h3 : ¬ p true 1 6 := fun t => c309 h _x23 h1 t _x42 _x38 _x33
  have h4 : ¬ p true 2 4 := fun t => c707 h _x27 h0 t _x33 _x38 _x42
  have h5 : ¬ p true 4 6 := fun t => c629 h h0 _x23 _x33 _x38 _x42 t
  exact c1287 h h2 _x29 _x31 h3 h4 _x37 _x40 h5
theorem c17240 (_x21 : ¬ p false 5 6) (_x29 : ¬ p true 1 3) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 3 6 := fun t => c772 h _x8 h0 _x14 _x19 _x20 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 5 := fun t => c17238 h t _x14 _x19 _x2 _x20 _x15 _x27 _x8 _x1
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c293 h h4 h5 t h7 h3 h1
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h10 : ¬ p true 4 5 := fun t => c661 h h9 h4 h1 h3 h7 t
  have h11 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : ¬ p true 3 4 := fun t => c667 h h9 h4 h1 h12 h7 t
  have h14 : ¬ p true 2 3 := fun t => c17239 h t h13 h12 h8 h10 _x29 h7 h4 _x27 _x1
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c794 h t _x8 h15 _x14 _x19 _x20
  have h17 : ¬ p false 2 4 := fun t => c17216 h h16 h2 t _x21 _x19 _x2 _x15 _x8 _x1
  have h18 : ¬ p true 2 4 := fun t => c17232 h h16 t _x21 h2 _x19 _x2 _x15 _x27 h11 _x1
  exact c13 h h17 h18
theorem c17241 (_x20 : p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 2 := fun t => c17197 h t _x20 _x15 _x6 _x8 _x1
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c17212 h t _x20 _x15 _x6 _x8 _x1)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c17229 h t _x20 _x15 _x6 _x8 _x1)
  have h9 : ¬ p false 3 6 := fun t => c772 h _x8 h0 h8 h7 _x20 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 3 5 := fun t => c17238 h t h8 h7 h5 _x20 _x15 h2 _x8 _x1
  have h12 : ¬ p true 1 3 := fun t => c6727 h h11 _x6 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c17240 h t h12 h8 h7 h5 _x20 _x15 h2 _x8 _x1)
  have h14 : ¬ p false 3 4 := fun t => c776 h _x8 h0 h8 h13 _x20 t
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c977 h _x1 h5 h3 _x6 t h14 h11 h9)
  have h17 : ¬ p true 1 4 := fun t => c173 h h6 h4 t h15 h10 h1
  have h18 : ¬ p false 1 4 := fun t => c796 h t _x8 h16 h8 h13 _x20
  exact c9 h h18 h17
theorem c17242 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c701 h _x25 _x24 t _x36 _x35 _x40
  have h1 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t _x35 _x36 _x41
  exact c17200 h _x24 h1 h0 _x28 _x42 _x31 _x30 _x32 _x35 _x40 _x36 _x27 _x25
theorem c17243 (_x39 : p true 3 6) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 2 3 := fun t => c723 h _x27 _x25 _x40 _x35 t _x39
  have h1 : ¬ p true 3 5 := fun t => c713 h _x26 _x25 _x34 _x36 _x39 t
  exact c16308 h h0 _x26 h1 _x30 _x24 _x31 _x32 _x34 _x27 _x28 _x35
theorem c17244 (_x38 : ¬ p true 3 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c16308 h t _x26 _x38 _x30 _x24 _x31 _x32 _x34 _x27 _x28 _x35)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1238 h _x28 _x30 _x31 _x32 _x24 t _x38 _x39)
  exact c717 h _x26 _x25 h1 h0 _x36 _x42
theorem c17245 (_x26 : p true 0 5) (_x34 : p true 2 4) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c17243 h t _x26 _x34 _x24 _x28 _x30 _x32 _x40 _x31 _x35 _x36 _x27 _x25
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17244 h t h0 _x26 _x34 _x24 _x42 _x28 _x30 _x32 _x31 _x35 _x36 _x27 _x25)
  have h2 : ¬ p true 2 3 := fun t => c725 h _x27 _x25 _x40 h1 t _x36
  have h3 : ¬ p true 3 4 := fun t => c719 h _x27 _x25 t h1 _x35 _x36
  exact c1240 h _x28 _x30 _x31 _x32 _x24 h2 h3 h0
theorem c17246 (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x19 : ¬ p false 4 5) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 0 3 := fun t => c17242 h t h7 _x28 _x30 _x32 h3 _x31 _x35 _x41 h5 h6 _x25
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c92 h h9 _x2 t h1 h4 _x17
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c17245 h t h11 h8 h7 _x28 _x30 _x32 h3 _x31 _x35 h5 h6 _x25
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c74 h h13 _x2 h0 h1 t _x17
  have h15 : ¬ p false 3 6 := fun t => c318 h h13 _x2 h0 h2 t _x17
  exact c1818 h _x4 h10 h14 _x19 _x6 _x15 h15 _x21
theorem c17247 (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 6 := fun t => c701 h _x25 _x24 t _x36 _x35 _x40
  have h1 : ¬ p true 3 4 := fun t => c687 h _x27 _x24 t _x40 _x35 _x36
  have h2 : ¬ p true 2 3 := fun t => c675 h _x27 _x24 t _x35 _x40 _x41
  have h3 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t _x35 _x36 _x41
  exact c1237 h _x28 _x30 _x31 _x32 h2 h1 h3 h0
theorem c17248 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x19 : ¬ p false 4 5) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x25 : p true 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 0 3 := fun t => c17247 h t _x28 _x30 _x32 h3 _x31 _x35 _x41 h2 h1 _x25
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c17246 h t _x2 _x17 _x28 _x30 _x32 _x19 _x31 _x35 _x41 _x15 _x6 _x4 _x25)
  exact c320 h h5 _x2 h0 h6 h7 _x17
theorem c17249 (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x23 : p true 0 2) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 0 3 := fun t => c17247 h t _x28 _x30 _x32 _x40 _x31 _x35 _x41 _x36 _x27 _x25
  have h1 : ¬ p true 2 3 := fun t => c725 h _x27 _x25 _x40 _x38 t _x36
  have h2 : ¬ p true 3 4 := fun t => c647 h _x27 _x23 _x35 _x38 t _x41
  exact c1240 h _x28 _x30 _x31 _x32 h0 h1 h2 _x39
theorem c17250 (_x2 : ¬ p false 0 2) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 1 5 := fun t => c409 h h1 h5 t h4 h2 h3
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 1 6 := fun t => c421 h h1 h5 t h2 h4 h7
  have h9 : ¬ p true 1 4 := fun t => c399 h _x27 h5 t h7 h4 h2
  have h10 : ¬ p true 1 2 := fun t => c387 h _x27 h5 t h4 h7 h3
  have h11 : ¬ p true 0 3 := fun t => c17247 h t h10 h9 h8 h7 h6 h4 h3 h2 _x27 h1
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h16 : ¬ p true 3 6 := fun t => c16953 h h7 h8 h3 _x27 t h15 h4 h2 _x1
  have h17 : ¬ p true 3 5 := fun t => c17249 h t h16 h15 h10 h9 h8 h7 h6 h4 h3 h2 _x27 h1
  have h18 : ¬ p true 5 6 := fun t => c17201 h h17 h16 h10 t h6 h9 h8 h4 h7 h15 h2 _x27 h1
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c1238 h h10 h9 h6 h8 h11 t h17 h16)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c1239 h h10 h9 h6 h8 h11 t h17 h16)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h22 : ¬ p true 0 5 := fun t => c731 h _x27 t h4 h20 h19 h3
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c356 h h23 h12 t h0 h14 h21
  have h25 : ¬ p false 3 4 := fun t => c564 h h23 h12 t h13 h14 h21
  exact c1468 h _x2 h24 _x14 _x15 _x4 h25 _x19 _x20
theorem c17251 (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 1 5 := fun t => c409 h h3 h1 t h4 h2 h0
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 1 6 := fun t => c421 h h3 h1 t h2 h4 h8
  have h10 : ¬ p true 1 4 := fun t => c399 h h7 h1 t h8 h4 h2
  have h11 : ¬ p true 1 2 := fun t => c387 h h7 h1 t h4 h8 h0
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h14 : ¬ p true 0 3 := fun t => c17247 h t h11 h10 h9 h8 h5 h4 h0 h2 h7 h3
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c17250 h t _x19 _x14 _x20 _x15 h7 _x4 _x1)
  have h17 : ¬ p false 3 5 := fun t => c17248 h h16 t h11 h10 h9 _x19 h5 h4 h0 _x15 _x6 _x4 h3
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c725 h h7 h3 h8 h18 t h2
  have h20 : ¬ p true 3 4 := fun t => c719 h h7 h3 t h18 h4 h2
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c1240 h h11 h10 h5 h9 h14 h19 h20 t)
  have h24 : ¬ p false 0 5 := fun t => c86 h t h16 h21 h22 h13 h6
  have h25 : ¬ p true 2 4 := fun t => c711 h h7 h3 t h4 h18 h23
  have h26 : p false 3 6 := Classical.byContradiction (fun t => c1868 h h24 _x14 h17 _x19 _x6 _x15 t _x20)
  have h27 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h25)
  exact c212 h h15 h16 h27 h13 h12 h26
theorem c17252 (_x40 : p true 4 5) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 6 := fun t => c421 h h0 h1 t _x36 _x35 _x40
  have h3 : ¬ p true 1 4 := fun t => c399 h _x27 h1 t _x40 _x35 _x36
  have h4 : ¬ p true 3 6 := fun t => c701 h h0 _x24 t _x36 _x35 _x40
  exact c17200 h _x24 _x38 h4 _x28 _x42 _x31 h3 h2 _x35 _x40 _x36 _x27 h0
theorem c17253 (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1117 h _x1 _x3 _x4 _x5 _x15 t _x20 _x21)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1119 h _x1 _x3 _x4 _x5 t _x15 _x20 _x21)
  exact c758 h h2 h0 _x13 _x19 _x17 h1
theorem c17254 (_x39 : p true 3 6) (_x37 : p true 3 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 0 2 := fun t => c655 h _x25 t _x35 _x42 _x39 _x37
  have h1 : ¬ p true 0 5 := fun t => c721 h t _x25 _x37 _x39 _x36 _x35
  exact c1561 h h0 _x28 _x33 _x34 h1 _x31 _x38 _x40
theorem c17255 (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p true 2 3 := fun t => c677 h h3 h2 t _x35 h4 h1
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 1 2 := fun t => c389 h h3 h6 t _x35 h4 h1
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 3 5 := fun t => c693 h h3 h2 t _x35 h8 h1
  have h10 : ¬ p true 1 5 := fun t => c409 h h3 h6 t _x35 h8 h1
  have h11 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h12 : ¬ p true 2 4 := fun t => c427 h h3 h6 _x32 h4 _x35 t
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c17253 h t h13 _x21 _x3 _x17 _x19 _x20 _x15 h11 _x1)
  have h15 : ¬ p false 3 4 := fun t => c70 h h14 _x2 h0 _x8 t _x19
  have h16 : ¬ p false 1 4 := fun t => c90 h h14 _x2 h13 t _x8 _x17
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : ¬ p true 0 5 := fun t => c689 h t h2 h17 h1 h8 _x35
  have h20 : ¬ p true 0 2 := fun t => c221 h h2 t h8 _x32 h18 h17
  exact c1561 h h20 h7 h5 h12 h19 h10 h9 _x40
theorem c17256 (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 2 3 := fun t => c677 h h2 h1 t _x35 h3 h0
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 1 2 := fun t => c389 h h2 h6 t _x35 h3 h0
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p true 3 5 := fun t => c693 h h2 h1 t _x35 h8 h0
  have h10 : ¬ p true 1 5 := fun t => c409 h h2 h6 t _x35 h8 h0
  have h11 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h13 : ¬ p false 0 5 := fun t => c82 h t _x2 h5 _x8 h12 _x19
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p false 2 4 := fun t => c17253 h h13 t _x21 _x3 _x17 _x19 _x20 _x15 h11 _x1
  have h16 : ¬ p true 3 4 := fun t => c689 h h14 h1 t h0 h8 _x35
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c1237 h h7 _x30 h10 _x32 h4 h16 h9 t)
  exact c703 h h14 h1 h18 h0 h17 _x35
theorem c17257 (_x21 : ¬ p false 5 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 3 5 := fun t => c693 h h1 h3 t _x35 h2 h0
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p true 1 5 := fun t => c409 h h1 h5 t _x35 h2 h0
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p true 1 2 := fun t => c389 h h1 h5 t _x35 h7 h0
  have h9 : ¬ p true 2 3 := fun t => c677 h h1 h3 t _x35 h7 h0
  have h10 : ¬ p true 4 5 := fun t => c17252 h t h8 h7 h4 h3 h6 _x35 h2 _x27 _x1
  have h11 : ¬ p true 1 6 := fun t => c17255 h t h10 _x21 _x3 _x2 _x17 _x19 _x35 _x20 _x15 _x8 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c17256 h t h11 _x21 _x3 _x2 _x17 _x19 _x35 _x20 _x15 _x8 _x1)
  have h13 : ¬ p true 2 4 := fun t => c395 h _x27 h5 h12 t _x35 h7
  have h14 : ¬ p true 0 2 := fun t => c405 h t h5 h12 h0 h7 _x35
  have h15 : ¬ p true 0 5 := fun t => c403 h t h5 h12 h0 h2 _x35
  exact c1561 h h14 h8 h9 h13 h15 h6 h4 h10
theorem c17258 (_x42 : p true 5 6) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p true 4 5 := fun t => c421 h h3 h2 _x32 h1 _x35 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 3 5 := fun t => c693 h h3 h6 t _x35 h1 h5
  have h8 : ¬ p true 1 5 := fun t => c409 h h3 h2 t _x35 h1 h5
  have h9 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h10 : ¬ p true 1 2 := fun t => c389 h h3 h2 t _x35 _x42 h5
  have h11 : ¬ p true 2 3 := fun t => c677 h h3 h6 t _x35 _x42 h5
  have h12 : ¬ p true 2 4 := fun t => c427 h h3 h2 _x32 _x42 _x35 t
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : ¬ p false 3 6 := fun t => c760 h _x8 h0 h14 _x19 _x21 t
  have h16 : ¬ p false 1 6 := fun t => c790 h t _x8 h13 h14 _x19 _x21
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c1121 h _x1 _x3 h9 t h16 _x15 h15 _x20)
  have h19 : ¬ p true 3 4 := fun t => c17254 h h17 t h12 h4 h11 h10 _x42 h7 h8 _x35 h1 h3
  have h20 : ¬ p false 3 4 := fun t => c70 h h18 _x2 h0 _x8 t _x19
  exact c16 h h20 h19
theorem c17259 (_x28 : p true 1 2) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 3 4 := fun t => c153 h _x24 h2 _x28 _x36 _x41 t
  have h4 : ¬ p true 0 5 := fun t => c487 h t h1 _x41 _x32 _x28 _x35
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  exact c70 h h6 _x2 h0 _x8 h5 _x19
theorem c17260 (_x9 : p false 1 4) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 5 := fun t => c82 h t _x2 _x12 _x8 _x9 _x19
  have h5 : ¬ p false 3 6 := fun t => c752 h _x9 h0 _x12 t _x21 _x19
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1121 h _x1 _x3 h2 h4 t _x15 h5 _x20)
  have h8 : ¬ p true 2 4 := fun t => c423 h h6 h3 _x32 h1 t _x35
  have h9 : ¬ p false 2 4 := fun t => c790 h h7 _x8 _x12 t _x19 _x21
  exact c13 h h9 h8
theorem c17261 (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 1 2 := fun t => c17259 h t _x32 h3 _x2 _x19 _x35 h2 h1 _x8 _x1
  have h5 : ¬ p true 5 6 := fun t => c17258 h t _x32 _x21 _x3 _x2 _x19 _x35 _x20 _x15 _x8 _x1
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h8 : ¬ p true 4 5 := fun t => c421 h h7 h6 _x32 h1 _x35 t
  have h9 : ¬ p true 1 5 := fun t => c409 h h7 h6 t _x35 h1 h2
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : ¬ p false 1 4 := fun t => c17260 h t h10 _x32 _x21 _x3 _x2 _x19 _x35 _x20 _x15 _x8 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c473 h t h7 h12 _x32 h1 _x35
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c70 h h14 _x2 h0 _x8 t _x19
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c181 h h3 h6 _x32 h1 t h16
  have h18 : ¬ p true 0 2 := fun t => c221 h h3 t h1 _x32 h12 h16
  exact c1559 h h18 h4 _x33 h17 h13 h9 h8 h5
theorem c17262 (_x32 : p true 1 6) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c17261 h t _x32 _x21 _x3 _x2 _x19 _x35 _x20 _x15 _x8 _x1)
  have h8 : ¬ p true 3 4 := fun t => c179 h h5 h6 _x32 h3 h7 t
  have h9 : ¬ p true 2 4 := fun t => c187 h h1 h6 _x32 h2 t h7
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : ¬ p false 0 5 := fun t => c70 h t _x2 h0 _x8 h10 _x19
  have h13 : ¬ p false 1 6 := fun t => c754 h t h0 h11 h10 _x17 _x21
  have h14 : ¬ p false 3 6 := fun t => c760 h _x8 h0 h11 _x19 _x21 t
  exact c1121 h _x1 _x3 h4 h12 h13 _x15 h14 _x20
theorem c17263 (_x12 : p false 2 3) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x10 : p false 1 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : ¬ p false 3 4 := fun t => c742 h _x11 h0 _x12 t _x19 _x21
  have h3 : ¬ p false 3 6 := fun t => c13137 h _x12 _x11 h0 _x1 _x21 _x17 _x19 _x3 _x10 t
  have h4 : ¬ p false 0 5 := fun t => c324 h t _x2 _x12 _x8 _x11 _x21
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  exact c721 h h7 h1 h5 h6 _x36 _x35
theorem c17264 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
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
  have h12 : ¬ p false 0 3 := fun t => c17154 h t _x17 h3 h10 h8 _x2 _x15 _x6 h1 _x8 h5
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c17257 h t h12 _x2 _x17 h3 h8 h2 _x15 h11 _x8 _x1)
  have h15 : ¬ p true 1 6 := fun t => c17262 h t h14 h12 _x2 _x17 h3 h8 h2 _x15 _x8 _x1
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c17263 h t h16 h14 h12 _x2 _x17 h3 h10 h8 h6 _x8 _x1
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c927 h _x1 h12 h1 _x6 h17 t _x14 _x15)
  have h20 : ¬ p true 1 4 := fun t => c175 h h13 h5 t h4 h6 h18
  have h21 : ¬ p false 3 6 := fun t => c760 h _x8 h0 h19 h3 h14 t
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h24 : ¬ p false 0 5 := fun t => c90 h t _x2 h19 h22 _x8 _x17
  have h25 : ¬ p true 0 5 := fun t => c729 h t h7 h4 h23 h18 h8
  exact c5 h h24 h25
theorem c17265 (_x5 : ¬ p false 0 5) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1122 h _x1 _x2 _x4 _x5 _x15 t _x20 _x21)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1124 h _x1 _x2 _x4 _x5 t _x15 _x20 _x21)
  exact c758 h h2 h0 _x13 _x19 _x17 h1
theorem c17266 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c17265 h t _x13 _x21 _x2 _x17 _x19 _x20 _x15 h1 _x1)
  have h3 : ¬ p false 0 3 := fun t => c106 h h2 t _x8 h0 _x13 _x19
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c1132 h _x1 _x2 h3 h1 _x15 t _x20 _x21)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c1134 h _x1 _x2 h3 h1 t _x15 _x20 _x21)
  exact c758 h h5 h0 _x13 _x19 _x17 h4
theorem c17268 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x25 : p true 0 4) : False := by
  have h0 : ¬ p true 3 5 := fun t => c693 h _x25 _x24 t _x35 _x36 _x41
  have h1 : ¬ p true 3 4 := fun t => c657 h _x24 _x23 _x35 _x42 _x41 t
  have h2 : ¬ p true 3 6 := fun t => c705 h _x25 _x24 t _x42 _x35 _x34
  exact c1237 h _x28 _x30 _x31 _x32 _x33 h1 h0 h2
theorem c17269 (_x33 : ¬ p true 2 3) (_x3 : p false 0 3) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : ¬ p true 1 6 := fun t => c427 h h2 h1 t _x42 _x35 _x34
  have h4 : ¬ p true 1 4 := fun t => c405 h _x23 h1 t _x41 _x42 _x35
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p true 1 2 := fun t => c389 h h2 h1 t _x35 _x42 _x41
  have h7 : ¬ p true 1 5 := fun t => c409 h h2 h1 t _x35 _x36 _x41
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : ¬ p false 0 5 := fun t => c114 h t _x3 h8 h0 h5 _x19
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c17268 h t _x33 h3 _x34 h4 h6 _x42 _x23 h7 _x35 _x41 _x36 h2
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c16308 h _x33 h10 t h4 h11 h7 h3 _x34 _x27 h6 _x35)
  have h13 : ¬ p true 3 4 := fun t => c719 h _x27 h2 t h12 _x35 _x36
  have h14 : ¬ p true 3 6 := fun t => c17225 h t h12 _x35 _x23 _x36 _x27 _x1
  exact c1240 h h6 h4 h7 h3 h11 _x33 h13 h14
theorem c17270 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x36 : p true 2 6) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h6 : ¬ p true 1 6 := fun t => c427 h h4 h1 t h2 h3 h5
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p true 1 4 := fun t => c405 h h8 h1 t h9 h2 h3
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p true 1 2 := fun t => c389 h h4 h1 t h3 h2 h9
  have h13 : ¬ p true 1 5 := fun t => c409 h h4 h1 t h3 _x36 h9
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c17269 h t _x3 h5 h2 h8 _x19 h3 h9 _x36 h14 _x1)
  have h16 : ¬ p true 3 5 := fun t => c17224 h h15 h2 t h3 h8 _x36 h14 _x1
  have h17 : ¬ p true 0 3 := fun t => c677 h h4 t h15 h3 h2 h9
  have h18 : ¬ p true 3 4 := fun t => c715 h h14 h4 t h15 h3 h2
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c1238 h h12 h10 h13 h6 h17 h18 h16 t)
  have h20 : ¬ p true 0 5 := fun t => c729 h t h4 h9 h19 h15 h3
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c114 h h21 _x3 t h0 h11 _x19
  have h23 : ¬ p false 3 6 := fun t => c578 h h21 _x3 t h7 h11 _x19
  exact c1568 h _x2 h22 _x13 _x14 _x6 h23 _x20 _x21
theorem c17271 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 0 2 := fun t => c17264 h t _x17 _x14 _x15 _x6 _x8 _x1
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c17251 h t _x14 h3 _x15 _x6 h2 _x1)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : ¬ p true 1 5 := fun t => c409 h h8 h6 t h9 h7 h5
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : ¬ p true 1 2 := fun t => c389 h h8 h6 t h9 h11 h5
  have h13 : ¬ p true 1 4 := fun t => c405 h h1 h6 t h5 h11 h9
  have h14 : ¬ p false 2 4 := fun t => c17266 h t _x21 h0 _x17 h4 h3 _x15 _x8 _x1
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c427 h h8 h6 t h11 h9 h15
  have h17 : ¬ p false 0 3 := fun t => c17270 h t h14 _x21 h0 h4 _x14 h3 h7 _x6 _x1
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c677 h h8 h18 t h9 h11 h5
  exact c17268 h h18 h19 h16 h15 h13 h12 h11 h1 h10 h9 h5 h7 h8
theorem c17272 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : ¬ p false 3 6 := fun t => c760 h _x8 h0 _x13 _x19 _x21 t
  have h5 : ¬ p false 0 5 := fun t => c106 h t _x3 _x8 h0 _x13 _x19
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c1126 h _x1 _x2 h2 h5 t _x15 h4 _x20)
  have h9 : ¬ p true 3 4 := fun t => c721 h h7 h3 t h6 h1 _x35
  have h10 : ¬ p false 3 4 := fun t => c754 h h8 h0 _x13 t _x17 _x21
  exact c16 h h10 h9
theorem c17273 (_x24 : p true 0 3) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 3 := fun t => c233 h h0 _x24 t _x32 _x36 _x34
  have h3 : ¬ p true 3 4 := fun t => c181 h _x24 h1 _x32 _x36 _x34 t
  have h4 : ¬ p true 3 6 := fun t => c213 h _x24 _x23 _x34 _x30 _x32 t
  exact c1689 h h2 _x33 h3 h4 _x26 _x31 _x40 _x42
theorem c17274 (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 1 3 := fun t => c163 h h0 h1 t _x39 _x36 _x34
  have h3 : ¬ p true 3 4 := fun t => c185 h _x23 h1 _x32 _x39 t _x34
  exact c1709 h _x24 h2 _x33 h3 _x26 _x31 _x40 _x42
theorem c17275 (_x33 : ¬ p true 2 3) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p false 1 4 := fun t => c114 h h1 _x3 h3 h0 t _x19
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c17273 h t h5 _x33 _x26 _x42 _x34 _x40 _x32 _x23 _x31 _x36 _x1
  have h7 : ¬ p true 3 6 := fun t => c17274 h t h6 _x33 _x26 _x42 _x34 _x40 _x32 _x23 _x31 _x36 _x1
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c1704 h h6 t _x33 h7 _x26 _x31 _x40 _x42)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c1694 h h6 _x33 t h7 _x26 _x31 _x40 _x42)
  exact c219 h h2 _x23 _x36 _x32 h8 h9
theorem c17276 (_x3 : p false 0 3) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h3 : ¬ p true 4 5 := fun t => c421 h h2 h1 _x32 h0 _x35 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p true 1 5 := fun t => c409 h h2 h1 t _x35 h0 h5
  have h7 : ¬ p false 2 4 := fun t => c17272 h t _x3 _x21 _x2 _x17 _x19 _x35 _x20 _x15 _x8 _x1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c427 h h2 h1 _x32 t _x35 h8
  have h10 : ¬ p true 0 5 := fun t => c423 h t h1 _x32 h5 h8 _x35
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c17275 h t h10 h9 h8 _x3 h3 _x32 h4 _x19 h6 h0 _x1)
  have h12 : ¬ p true 3 4 := fun t => c179 h h2 h1 _x32 h0 h11 t
  have h13 : ¬ p true 1 3 := fun t => c157 h h2 h1 t h11 h0 h5
  have h14 : ¬ p true 0 3 := fun t => c187 h t h1 _x32 h5 h8 h11
  have h15 : ¬ p true 3 6 := fun t => c183 h h2 h1 _x32 t h11 h8
  exact c1699 h h14 h13 h12 h15 h10 h6 h3 h9
theorem c17277 (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x32 : p true 1 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 3 6 := fun t => c760 h _x8 h0 _x13 _x19 _x21 t
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c1136 h _x1 _x2 _x3 h2 t _x15 h5 _x20)
  have h7 : ¬ p false 2 3 := fun t => c790 h h6 _x8 t _x13 _x19 _x21
  have h8 : ¬ p false 3 4 := fun t => c754 h h6 h0 _x13 t _x17 _x21
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  exact c179 h h3 h4 _x32 h1 h9 h10
theorem c17278 (_x32 : p true 1 6) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c17271 h t _x17 _x14 _x15 _x6 _x8 _x1)
  have h2 : ¬ p false 0 2 := fun t => c17264 h t _x17 _x14 _x15 _x6 _x8 _x1
  have h3 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h4 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c17251 h t _x14 h4 _x15 _x6 h3 _x1)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 0 3 := fun t => c17276 h t _x32 h1 h2 _x17 h5 h6 h4 _x15 _x8 _x1
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p false 2 4 := fun t => c17277 h t h12 _x32 h1 h2 _x17 h5 h4 _x15 _x8 _x1
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c927 h _x1 h12 h3 _x6 t h14 _x14 _x15)
  have h17 : ¬ p true 0 5 := fun t => c423 h t h11 _x32 h7 h15 h6
  have h18 : ¬ p true 1 3 := fun t => c233 h h10 h13 t _x32 h8 h15
  have h19 : ¬ p true 3 4 := fun t => c181 h h13 h11 _x32 h8 h15 t
  have h20 : ¬ p true 2 3 := fun t => c187 h h13 h11 _x32 h7 h15 t
  have h21 : ¬ p true 1 4 := fun t => c14413 h h11 h6 h20 t h15 h17 h7 h13 h8 h9 h19 h18
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : ¬ p false 1 6 := fun t => c742 h t h0 h16 h22 h5 h1
  have h25 : ¬ p false 3 6 := fun t => c752 h h23 h0 h16 t h1 h5
  exact c1136 h _x1 h2 h12 h3 h24 _x15 h25 h4
theorem c17279 (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x20 : ¬ p false 4 6) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 3 4 := fun t => c742 h _x11 h0 _x12 t _x19 _x21
  have h4 : ¬ p false 0 5 := fun t => c356 h t _x3 _x12 h0 _x11 _x21
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c1025 h _x1 _x2 h4 _x6 t _x13 h3 _x20)
  have h8 : ¬ p true 3 6 := fun t => c733 h h2 h6 _x35 h1 h5 t
  have h9 : ¬ p false 3 6 := fun t => c752 h h7 h0 _x12 t _x21 _x19
  exact c18 h h9 h8
theorem c17280 (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x5 : p false 0 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x31 : ¬ p true 1 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p false 1 4 := fun t => c564 h _x5 _x3 h0 t _x11 _x21
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p true 4 5 := fun t => c399 h _x27 _x22 h2 t _x35 _x36
  have h4 : ¬ p true 5 6 := fun t => c395 h _x27 _x22 h2 _x34 _x35 t
  have h5 : ¬ p true 3 6 := fun t => c167 h _x27 _x22 h2 _x34 _x33 t
  have h6 : ¬ p true 0 5 := fun t => c403 h t _x22 h2 _x41 _x36 _x35
  have h7 : ¬ p true 0 3 := fun t => c175 h t _x22 h2 _x41 _x36 _x33
  exact c1699 h h7 _x29 _x37 h5 h6 _x31 h3 h4
theorem c17281 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p true 1 6 := fun t => c17278 h t _x17 _x14 _x15 _x6 _x8 _x1
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c17271 h t _x17 _x14 _x15 _x6 _x8 _x1)
  have h3 : ¬ p false 0 2 := fun t => c17264 h t _x17 _x14 _x15 _x6 _x8 _x1
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : ¬ p false 4 6 := fun t => c17241 h t _x15 _x6 _x8 _x1
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c17251 h t _x14 h5 _x15 _x6 h4 _x1)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 1 5 := fun t => c409 h h10 h8 t h11 h9 h7
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h14 : ¬ p false 2 4 := fun t => c17272 h t _x3 h2 h3 _x17 h6 h11 h5 _x15 _x8 _x1
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p false 2 3 := fun t => c17279 h t h14 _x3 h1 h2 h3 h6 h11 h5 _x6 _x1
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c917 h _x1 h4 t _x6 h16 h14 _x14 _x15)
  have h19 : ¬ p true 1 3 := fun t => c157 h h10 h8 t h17 h9 h7
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c17280 h t h19 h18 h17 h15 _x3 h1 h2 h12 h11 h7 h9 h13 h8)
  have h21 : ¬ p true 1 4 := fun t => c171 h h13 h8 t h20 h17 h9
  have h22 : ¬ p true 3 5 := fun t => c719 h h13 h10 h20 t h11 h9
  have h23 : ¬ p true 5 6 := fun t => c715 h h13 h10 h20 h17 h11 t
  have h24 : ¬ p true 0 5 := fun t => c731 h h13 t h11 h17 h20 h7
  have h25 : ¬ p true 1 2 := fun t => c143 h h13 h8 t h17 h20 h7
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c1338 h h25 h19 h21 h0 h24 h22 t h23)
  have h28 : ¬ p false 3 6 := fun t => c578 h h18 _x3 t h1 h26 h6
  have h29 : ¬ p true 3 6 := fun t => c723 h h13 h10 h27 h11 h17 t
  exact c18 h h28 h29
theorem c17282 (_x13 : p false 2 4) (_x24 : p true 0 3) (_x32 : ¬ p true 1 6) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x35 : p true 2 5) (_x41 : p true 4 6) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : ¬ p true 3 5 := fun t => c693 h h1 _x24 t _x35 _x36 _x41
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 3 6 := fun t => c760 h _x8 h0 _x13 _x19 _x21 t
  have h6 : ¬ p false 2 3 := fun t => c790 h h3 _x8 t _x13 _x19 _x21
  have h7 : ¬ p false 3 4 := fun t => c754 h h3 h0 _x13 t _x17 _x21
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h11 : ¬ p true 4 5 := fun t => c701 h h1 _x24 h8 _x36 _x35 t
  have h12 : ¬ p true 1 2 := fun t => c151 h h1 h4 t _x36 h8 h10
  have h13 : ¬ p true 0 5 := fun t => c721 h t h1 h10 h8 _x36 _x35
  have h14 : ¬ p true 1 4 := fun t => c173 h _x23 h4 t h10 h8 _x36
  have h15 : ¬ p true 1 3 := fun t => c157 h h1 h4 t h9 _x36 _x41
  have h16 : ¬ p true 5 6 := fun t => c677 h h1 _x24 h9 _x35 t _x41
  exact c1338 h h12 h15 h14 _x32 h13 h2 h11 h16
end A5.SevenCert
