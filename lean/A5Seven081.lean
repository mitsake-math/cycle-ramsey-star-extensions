import A5Seven080
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c17491 (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x11 : p false 1 6) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c17490 h t _x3 _x2 _x21 _x14 _x11 _x1 _x6 _x17 _x20 _x8 _x15 _x19
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1027 h _x1 _x2 _x3 _x6 t h0 _x19 _x20)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c1028 h _x1 _x2 _x3 _x6 t h0 _x19 _x20)
  exact c816 h h2 _x8 _x17 _x21 _x15 h1
theorem c17492 (_x17 : p false 3 5) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c17487 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 0 6 := fun t => c378 h t _x5 _x17 h6 h0 h7
  have h10 : ¬ p false 0 1 := fun t => c270 h _x5 t h0 h7 h4 _x17
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h13 : ¬ p true 1 6 := fun t => c447 h h11 _x23 _x34 h8 _x31 t
  have h14 : ¬ p true 2 5 := fun t => c407 h h11 h12 _x31 t _x34 h2
  have h15 : ¬ p true 5 6 := fun t => c417 h _x23 h12 _x31 t h2 _x34
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h19 : ¬ p false 0 2 := fun t => c338 h _x5 t h7 h16 h6 _x17
  have h20 : ¬ p false 0 3 := fun t => c366 h _x5 t h4 h16 h0 h17
  exact c17491 h h20 h19 _x19 h18 h17 h16 h10 h9 _x17 h1 h6 h7
theorem c17493 (_x3 : ¬ p false 0 3) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h3 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h4 : ¬ p false 4 6 := fun t => c17487 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h5 : ¬ p false 3 5 := fun t => c17492 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h6 : ¬ p true 3 4 := fun t => c17489 h h5 t h4 h3 _x34 h2 _x5 _x23 h1 _x36 _x31
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h15 : ¬ p true 1 4 := fun t => c93 h h14 _x23 _x34 t _x31 h8
  have h16 : ¬ p true 5 6 := fun t => c645 h h14 _x23 _x34 h9 t h8
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 0 1 := fun t => c516 h _x5 t h17 h7 h10 h18
  have h20 : ¬ p false 2 5 := fun t => c774 h h17 h0 t h18 h10 h7
  have h21 : ¬ p false 0 2 := fun t => c312 h _x5 t h0 h12 h10 h18
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c1086 h h19 h21 _x3 h2 t h20 h5 _x19)
  have h24 : ¬ p true 2 3 := fun t => c63 h h11 h22 _x31 h8 t _x34
  have h25 : ¬ p false 2 3 := fun t => c836 h h23 h17 h7 t h13 h18
  exact c12 h h25 h24
theorem c17494 (_x34 : p true 2 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 3 6 := fun t => c17474 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c17487 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 3 5 := fun t => c17492 h t _x34 _x5 _x23 _x36 _x19 _x31
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c17489 h h10 t h8 h6 _x34 h1 _x5 _x23 h3 _x36 _x31
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c17493 h t _x34 _x5 _x23 _x36 _x19 _x31)
  have h15 : ¬ p false 5 6 := fun t => c348 h _x5 h14 h4 h0 h5 t
  have h16 : ¬ p false 1 5 := fun t => c368 h _x5 h14 h7 h5 h0 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c417 h _x23 t _x31 h17 h9 _x34
  have h19 : ¬ p true 1 2 := fun t => c437 h h2 _x23 t _x31 h17 h9
  have h20 : ¬ p true 0 3 := fun t => c645 h t _x23 _x34 h9 h17 h11
  have h21 : ¬ p true 2 3 := fun t => c629 h h2 _x23 t h11 h17 h9
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h23 : ¬ p false 2 5 := fun t => c282 h _x5 h22 h4 h7 h5 t
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  have h25 : ¬ p true 1 6 := fun t => c453 h h2 _x23 h24 _x31 t h9
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c1255 h h18 h19 t h25 h20 h21 h12 h6)
  have h28 : ¬ p false 2 4 := fun t => c180 h h14 h22 h26 h5 t h13
  have h29 : ¬ p true 0 6 := fun t => c443 h t _x23 _x34 h27 _x31 h17
  have h30 : p false 1 4 := Classical.byContradiction (fun t => c1777 h h1 t h28 h8 h16 h23 h10 h15)
  have h31 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h29)
  exact c242 h h31 h14 h13 h30 h0 h5
theorem c17495 (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p false 1 5 := fun t => c368 h _x5 _x3 _x18 _x15 h0 t
  have h3 : ¬ p false 4 6 := fun t => c148 h _x3 _x1 h0 _x13 t _x18
  have h4 : ¬ p false 1 4 := fun t => c168 h _x3 _x1 t _x13 _x15 _x18
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c17488 h t h2 _x21 _x3 _x14 _x1 _x17 h3 _x18 _x4 _x15)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : ¬ p false 0 6 := fun t => c146 h t _x1 h0 _x13 h5 _x18
  have h9 : ¬ p true 0 6 := fun t => c451 h t _x23 h1 _x31 h7 h6
  exact c6 h h8 h9
theorem c17496 (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p false 3 6 := fun t => c17495 h t _x1 _x14 _x21 _x3 _x17 _x13 _x4 _x5 _x23 _x15 _x31
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c649 h h4 _x23 h1 h3 h6 t
  have h8 : ¬ p true 3 4 := fun t => c655 h h4 _x23 h1 h2 h6 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  exact c152 h _x3 _x1 h0 _x15 h9 h10
theorem c17497 (_x39 : p true 3 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p true 4 6 := fun t => c649 h h5 _x23 h2 h4 _x39 t
  have h8 : ¬ p true 3 4 := fun t => c655 h h5 _x23 h2 h3 _x39 t
  have h9 : ¬ p true 1 6 := fun t => c541 h h5 h1 t _x39 h4 h6
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : ¬ p false 0 6 := fun t => c226 h t _x3 _x8 h0 _x13 h10
  have h14 : ¬ p false 0 2 := fun t => c200 h _x3 t h0 h12 h10 h11
  exact c1072 h _x1 h14 _x4 h13 _x14 _x17 _x19 _x21
theorem c17498 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p false 0 6 := fun t => c226 h t _x3 _x8 h0 _x13 _x20
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c1072 h _x1 t _x4 h4 _x14 _x17 _x19 _x21)
  have h6 : ¬ p false 1 4 := fun t => c224 h _x3 h5 _x15 _x20 t _x8
  have h7 : ¬ p false 1 6 := fun t => c216 h _x3 h5 _x13 _x20 t _x8
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  exact c457 h h3 _x23 h1 h2 h9 h8
theorem c17499 (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 5 6 := fun t => c348 h _x5 _x3 h3 h0 h1 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p false 0 1 := fun t => c17496 h t _x14 h4 _x3 _x17 h8 h9 _x5 _x23 h1 _x31
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c17497 h t h12 _x14 h4 _x3 _x17 h8 h9 _x23 h3 _x19
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c368 h _x5 _x3 h15 h1 h0 t
  have h17 : ¬ p false 4 6 := fun t => c17498 h t h12 _x14 h4 _x3 _x17 h8 h9 _x23 h3 h1 _x19
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c629 h h10 _x23 t h6 h5 h18
  have h20 : ¬ p true 1 6 := fun t => c453 h h10 _x23 h11 _x31 t h18
  have h21 : ¬ p true 1 4 := fun t => c405 h _x23 h13 t h18 h5 h11
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h24 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c13716 h _x3 h22 _x17 h24 t h4 _x19 h8 h12 h16 h23 h1)
  exact c212 h _x3 h25 h8 h24 h23 h15
theorem c17500 (_x22 : p true 0 1) (_x24 : ¬ p true 0 3) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c541 h _x25 _x22 _x32 t _x38 _x40
  have h1 : ¬ p true 3 4 := fun t => c547 h _x25 _x22 _x32 _x42 _x38 t
  exact c1440 h _x28 _x34 _x35 _x36 _x24 _x29 h1 h0
theorem c17501 (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p false 5 6 := fun t => c348 h _x5 _x3 h7 h0 h8 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c17499 h t _x3 _x17 _x5 _x23 _x36 _x19 _x31)
  have h13 : ¬ p false 1 6 := fun t => c352 h _x5 _x3 h7 t h8 h12
  have h14 : ¬ p false 1 4 := fun t => c110 h _x5 _x3 h7 t h3 h12
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : ¬ p true 1 2 := fun t => c441 h h5 _x23 t h15 h11 h9
  have h18 : ¬ p true 2 5 := fun t => c457 h h5 _x23 t h11 h15 h16
  have h19 : ¬ p true 0 3 := fun t => c577 h h5 t h1 h11 h15 h16
  have h20 : ¬ p true 0 1 := fun t => c17500 h t h19 h18 h17 h15 h11 h1 h2 h5 h6 _x36 h9
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c282 h _x5 h21 h7 t h8 h12
  have h23 : ¬ p false 3 4 := fun t => c38 h _x5 h21 h7 t h3 h12
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h26 : ¬ p true 0 6 := fun t => c591 h t h5 h16 _x31 h1 h24
  exact c2304 h h5 h15 h17 h2 h26 h16 _x36 h25 h1 h24 h9 h11
theorem c17502 (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 3 6 := fun t => c282 h _x5 _x1 h1 t h2 h3
  have h5 : ¬ p false 3 4 := fun t => c38 h _x5 _x1 h1 t h0 h3
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : ¬ p true 2 3 := fun t => c633 h _x25 _x23 t h6 _x42 _x40
  have h9 : ¬ p true 1 6 := fun t => c581 h _x25 _x24 h6 t _x31 _x40
  have h10 : ¬ p true 1 4 := fun t => c585 h _x25 _x24 h6 _x42 _x31 t
  have h11 : ¬ p true 0 1 := fun t => c535 h _x25 t _x31 _x42 h6 h7
  exact c1202 h h11 _x29 h10 h9 h8 _x34 _x35 _x36
theorem c17503 (_x39 : p true 3 6) (_x9 : p false 1 4) (_x11 : p false 1 6) (_x35 : p true 2 5) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 4 6 := fun t => c649 h h2 _x23 _x35 h1 _x39 t
  have h5 : ¬ p true 2 3 := fun t => c633 h h2 _x23 t _x39 h0 h3
  have h6 : ¬ p true 3 4 := fun t => c655 h h2 _x23 _x35 h0 _x39 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h10 : ¬ p false 2 5 := fun t => c402 h _x5 _x1 _x9 h7 _x15 t
  have h11 : ¬ p false 0 2 := fun t => c13106 h _x9 h8 h7 _x8 _x17 h9 _x15 _x11 t _x21
  exact c2460 h _x4 _x3 h11 _x19 _x17 _x21 h10 _x15 h9 _x13 _x8
theorem c17504 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2460 h _x4 _x3 t _x19 _x17 _x21 _x14 _x15 _x16 _x13 _x8)
  exact c184 h h0 _x1 _x11 _x18 _x16 _x13
theorem c17505 (_x30 : ¬ p true 1 4) (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h6 : ¬ p false 0 3 := fun t => c17501 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c17502 h t h8 _x1 h7 h5 h4 _x5 _x23 h2 _x36 h1 _x31)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h15 : ¬ p true 3 6 := fun t => c17503 h t h14 _x11 h9 _x21 _x1 h6 _x17 h11 h3 _x5 _x23 h12 h13 _x19
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c282 h _x5 _x1 h12 h16 h13 t
  have h18 : ¬ p false 3 4 := fun t => c17504 h t h17 h16 _x11 _x21 _x1 h6 _x17 h11 h3 h12 h13 _x19
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c79 h h4 _x23 t _x31 h10 h19
  have h21 : ¬ p true 4 6 := fun t => c657 h h7 _x23 h9 h8 t h19
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c164 h t _x1 h12 h16 h22 h11
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c1062 h h23 h6 h3 t h17 _x17 _x19 _x21)
  have h25 : ¬ p false 2 3 := fun t => c10571 h h13 _x1 _x21 h14 h0 t h17 h11 h24 _x5
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h27 : ¬ p true 0 1 := fun t => c59 h h4 t _x31 h9 h26 h19
  have h28 : ¬ p true 0 6 := fun t => c715 h t h4 h19 h26 h9 h8
  exact c1411 h h27 h20 h2 _x30 h28 _x36 h15 h21
theorem c17506 (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h5 : ¬ p false 0 3 := fun t => c17501 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c17502 h t h7 _x1 h6 h4 h3 _x5 _x23 h1 _x36 h0 _x31)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c17505 h t _x11 _x21 _x1 _x17 _x5 _x23 _x36 _x19 _x31)
  have h13 : ¬ p true 3 6 := fun t => c585 h h3 h6 t h7 _x31 h12
  have h14 : ¬ p true 3 4 := fun t => c101 h h6 _x23 h8 _x31 h12 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : ¬ p false 2 5 := fun t => c282 h _x5 _x1 h10 h15 h11 t
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2460 h h2 h5 t _x19 _x17 _x21 h17 h11 h16 h9 h10)
  exact c184 h h18 _x1 _x11 h15 h16 h9
theorem c17507 (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c17501 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : ¬ p false 1 6 := fun t => c17506 h t _x21 _x1 _x17 _x5 _x23 _x36 _x19 _x31
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 1 2 := fun t => c441 h h6 _x23 t h13 h11 h10
  have h15 : ¬ p true 3 6 := fun t => c581 h h6 h1 t h13 _x31 h10
  have h16 : ¬ p true 4 6 := fun t => c573 h h6 h1 h2 _x31 h13 t
  have h17 : ¬ p true 1 4 := fun t => c577 h h6 h1 h2 h11 h13 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h20 : ¬ p false 2 5 := fun t => c282 h _x5 _x1 h8 h18 h9 t
  have h21 : ¬ p false 0 2 := fun t => c164 h t _x1 h8 h18 h19 h4
  have h22 : ¬ p false 3 4 := fun t => c2460 h h5 h0 h21 _x19 _x17 _x21 h20 h9 t h4 h8
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h24 : ¬ p true 0 1 := fun t => c547 h h6 t h13 h11 h2 h23
  have h25 : ¬ p true 0 6 := fun t => c599 h t h6 h23 h2 _x31 h13
  exact c1411 h h24 h14 h7 h17 h25 _x36 h15 h16
theorem c17508 (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c17507 h t _x1 _x17 _x5 _x23 _x36 _x19 _x31)
  have h9 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 h6 t h7 h8
  have h10 : ¬ p false 1 4 := fun t => c396 h _x5 _x1 t h2 h7 h8
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  exact c89 h h4 _x23 h11 h0 _x31 h12
theorem c17509 (_x37 : p true 3 4) (_x11 : p false 1 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c89 h _x25 _x23 t _x38 _x31 _x30
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 2 5 := fun t => c53 h _x23 _x22 _x30 _x37 _x38 t
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c376 h t _x5 h3 h1 _x8 _x11
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c527 h h5 _x22 _x31 _x38 _x37 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c5590 h _x25 h2 t _x30 h5 _x34 _x31 h6 _x37 _x23 _x38)
  exact c563 h h5 _x24 _x37 _x30 _x31 h7
theorem c17510 (_x11 : p false 1 6) (_x30 : p true 1 4) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : ¬ p true 2 3 := fun t => c89 h h2 _x23 t h0 _x31 _x30
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 0 1 := fun t => c17508 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c17501 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : ¬ p false 0 2 := fun t => c324 h _x5 t h4 h12 _x11 _x21
  have h15 : ¬ p true 3 4 := fun t => c17509 h t _x11 _x30 h6 h8 h0 h9 h2 _x5 _x23 h12 _x31
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c804 h t h12 h16 h10 h13 _x21
  have h18 : ¬ p false 2 5 := fun t => c802 h _x11 h12 h16 h10 t _x21
  exact c1086 h h5 h14 h7 h1 h17 h18 _x17 _x19
theorem c17511 (_x30 : p true 1 4) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c17508 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h2 : ¬ p false 0 3 := fun t => c17501 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 2 3 := fun t => c89 h h8 _x23 t h4 _x31 _x30
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c17510 h t _x30 _x21 _x17 _x5 _x23 _x36 _x19 _x31
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c581 h h8 h3 t h15 _x31 h11
  have h17 : ¬ p true 4 6 := fun t => c573 h h8 h3 h4 _x31 h15 t
  have h18 : ¬ p true 0 6 := fun t => c575 h t h3 h4 h11 _x30 h15
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h18)
  have h22 : ¬ p false 0 2 := fun t => c312 h _x5 t h0 h10 h19 _x21
  have h23 : ¬ p false 1 5 := fun t => c792 h t h10 h13 h6 h20 _x21
  have h24 : ¬ p false 2 5 := fun t => c374 h h21 _x5 t h0 h10 h19
  exact c1086 h h1 h22 h2 h7 h23 h24 _x17 _x19
theorem c17512 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c824 h _x9 _x8 _x18 _x21 t _x13
  have h2 : ¬ p false 0 2 := fun t => c312 h _x5 t h0 _x8 _x18 _x21
  have h3 : ¬ p false 1 5 := fun t => c828 h t _x9 _x13 _x12 _x18 _x21
  exact c1086 h _x1 h2 _x3 _x4 h3 h1 _x17 _x19
theorem c17513 (_x12 : p false 2 3) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 3 6 := fun t => c17512 h t _x12 _x9 _x21 _x1 _x3 _x17 _x13 _x4 _x5 _x8 _x19
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c581 h h3 h1 h6 t _x31 h4
  have h8 : ¬ p true 4 6 := fun t => c529 h h3 h0 _x31 h2 h6 t
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h11 : ¬ p false 0 2 := fun t => c324 h _x5 t _x12 _x8 h9 _x21
  have h12 : ¬ p false 1 5 := fun t => c792 h t _x8 _x12 _x13 h10 _x21
  have h13 : ¬ p false 2 5 := fun t => c796 h _x9 _x8 _x12 t _x21 h10
  exact c1086 h _x1 h11 _x3 _x4 h12 h13 _x17 _x19
theorem c17514 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c1086 h _x1 t _x3 _x4 _x10 _x14 _x17 _x19)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c1071 h _x1 _x3 _x4 t _x10 _x14 _x17 _x19)
  have h5 : ¬ p false 4 6 := fun t => c432 h _x5 h3 h0 _x9 t _x21
  have h6 : ¬ p true 4 6 := fun t => c10556 h _x16 t h3 h2 _x31 _x15 h1 _x9 h0 h4
  exact c20 h h5 h6
theorem c17515 (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 1 := fun t => c17508 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c17501 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : ¬ p true 1 4 := fun t => c17511 h t _x21 _x17 _x5 _x23 _x36 _x19 _x31
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c17513 h t h14 _x21 h1 h3 _x17 h6 h7 _x5 h10 _x19 _x31
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 3 4 := fun t => c69 h _x23 h2 _x31 h12 t h16
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c804 h t h10 h18 h6 h11 _x21
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c17514 h t h19 h18 h14 _x21 h1 h3 _x17 h7 _x5 h11 _x19 _x31)
  have h21 : ¬ p false 1 6 := fun t => c802 h t h10 h18 h6 h20 _x21
  have h22 : ¬ p false 3 6 := fun t => c774 h h14 h0 h20 _x21 t h18
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  exact c581 h h8 h4 h24 h23 _x31 h12
theorem c17516 (_x6 : p false 0 6) (_x14 : p false 2 5) (_x9 : p false 1 4) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c374 h _x6 _x5 _x14 h0 _x8 t
  have h2 : ¬ p false 1 6 := fun t => c496 h _x6 _x5 _x14 _x13 _x9 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  exact c581 h _x25 _x24 h3 h4 _x31 _x40
theorem c17517 (_x39 : p true 3 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x42 : p true 5 6) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c581 h _x25 _x24 _x39 t _x31 _x40
  have h1 : ¬ p true 4 6 := fun t => c529 h _x25 _x22 _x31 _x38 _x39 t
  have h2 : ¬ p true 2 3 := fun t => c633 h _x25 _x23 t _x39 _x42 _x40
  have h3 : ¬ p true 3 4 := fun t => c535 h _x25 _x22 _x31 _x42 _x39 t
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  exact c850 h h4 _x10 _x14 h6 h7 h5
theorem c17518 (_x14 : p false 2 5) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c17515 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 0 1 := fun t => c17508 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c17501 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : ¬ p false 0 6 := fun t => c17516 h t _x14 _x9 h5 h8 h10 _x5 h12 h14 _x31
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c1068 h h2 h4 h9 h15 t _x17 _x19 h0)
  have h17 : ¬ p true 3 6 := fun t => c17517 h t h16 _x14 h1 h3 h5 h6 h10 _x23 h14 _x31
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c840 h h16 _x9 t h18 h13 _x14
  have h20 : ¬ p false 4 6 := fun t => c822 h h16 h12 h18 t h8 _x14
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  exact c537 h h5 h3 _x31 h1 h22 h21
theorem c17519 (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c17515 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p false 0 1 := fun t => c17508 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c17501 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h10)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p false 2 5 := fun t => c17518 h t _x9 _x17 _x5 _x23 _x36 _x19 _x31
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c1067 h h2 h4 h8 t h14 _x17 _x19 h0)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c1082 h h2 t h4 h8 h14 _x17 _x19 h0)
  have h17 : ¬ p false 3 6 := fun t => c210 h h15 h16 h7 _x9 h11 t
  have h18 : ¬ p false 1 5 := fun t => c492 h h15 _x5 t _x9 h7 h12
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : ¬ p true 1 6 := fun t => c581 h h9 h5 h19 t _x31 h13
  have h21 : ¬ p true 3 4 := fun t => c535 h h9 h3 _x31 h1 h19 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  exact c13862 h h8 h14 h4 h2 h7 h0 h18 h22 h12 h23 h11
theorem c17520 (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1067 h _x1 _x3 _x4 t _x14 _x17 _x19 _x21)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c13862 h _x4 _x14 _x3 _x1 _x13 _x21 t _x11 _x15 _x16 _x8)
  exact c370 h h1 _x5 h2 h0 _x12 _x18
theorem c17521 (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 0 3 := fun t => c17501 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 0 1 := fun t => c17508 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p false 5 6 := fun t => c17515 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p false 1 4 := fun t => c17519 h t _x17 _x5 _x23 _x36 _x19 _x31
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c89 h h3 _x23 t h7 _x31 h15
  have h17 : ¬ p true 4 6 := fun t => c525 h h9 h11 h15 t h13 h7
  have h18 : ¬ p true 1 6 := fun t => c577 h h3 h9 h7 h13 t h15
  have h19 : ¬ p true 3 6 := fun t => c585 h h3 h9 t h13 _x31 h15
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h24 : ¬ p true 3 4 := fun t => c17509 h t h22 h15 h11 h9 h7 h0 h3 _x5 _x23 h5 _x31
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h24)
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c17520 h t h25 h23 h22 h20 h12 h10 h8 _x17 h1 h2 _x5 h5 h6 _x19)
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c13836 h h26 h21 h2 _x19 h8 h10 t h20 h1 h12 _x5 h22 h5)
  exact c822 h h27 h5 h23 h21 h1 h26
theorem c17523 (_x39 : p true 3 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c581 h _x25 _x24 _x39 t _x31 _x40
  have h1 : ¬ p true 1 4 := fun t => c585 h _x25 _x24 _x39 _x42 _x31 t
  have h2 : ¬ p true 3 4 := fun t => c535 h _x25 _x22 _x31 _x42 _x39 t
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  exact c838 h h3 h4 h5 _x17 _x14 _x15
theorem c17524 (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 4 6 := fun t => c768 h _x9 h0 _x14 _x17 h1 t
  have h4 : ¬ p false 1 6 := fun t => c830 h t _x9 h2 _x14 _x17 h1
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : ¬ p true 1 2 := fun t => c437 h _x25 _x23 t _x31 _x42 h5
  have h8 : ¬ p true 3 5 := fun t => c573 h _x25 _x24 t _x31 h6 h5
  have h9 : ¬ p true 2 5 := fun t => c453 h _x25 _x23 t _x31 h6 h5
  exact c1437 h h7 _x34 h9 _x36 _x29 _x37 h8 _x39
theorem c17525 (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x42 : p true 5 6) (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c577 h _x25 _x24 t _x42 _x32 _x30
  have h1 : ¬ p true 2 5 := fun t => c457 h _x25 _x23 t _x42 _x32 _x30
  exact c1437 h _x28 _x34 h1 _x36 _x29 _x37 h0 _x39
theorem c17526 (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p true 3 6 := fun t => c17523 h t _x42 _x14 _x24 _x22 _x17 _x25 h0 _x40 _x31
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c17524 h t _x37 h1 _x42 _x14 _x24 _x17 _x34 _x25 _x23 _x29 _x36 _x31
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 1 2 := fun t => c431 h _x27 _x23 t h5 _x40 _x42
  have h7 : ¬ p true 1 6 := fun t => c17525 h t h6 h5 _x37 h1 _x42 _x24 _x34 _x25 _x23 _x29 _x36
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c810 h h8 h3 _x17 _x14 h2 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p true 2 5 := fun t => c405 h _x23 _x22 h5 h10 _x42 t
  exact c16560 h _x34 h6 _x22 h11 h5 _x37 _x36 _x40 h10 _x27 _x29 _x31
theorem c17527 (_x42 : p true 5 6) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 3 6 := fun t => c17523 h t _x42 _x14 _x24 _x22 _x17 _x25 h1 _x40 _x31
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c17526 h t _x42 _x14 _x24 _x22 _x27 _x17 _x34 _x25 _x23 _x29 _x36 _x40 _x31)
  have h5 : ¬ p true 1 6 := fun t => c549 h _x24 _x22 t _x42 _x40 h4
  have h6 : ¬ p true 1 4 := fun t => c563 h _x27 _x24 h4 t _x31 _x42
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  exact c830 h h7 h8 h0 _x14 _x17 h3
theorem c17528 (_x14 : p false 2 5) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17521 h t _x5 _x23 _x36 _x19 _x31)
  have h7 : ¬ p false 0 6 := fun t => c378 h t _x5 h6 h5 h0 h3
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h14 : ¬ p true 5 6 := fun t => c17527 h t _x14 h1 h2 h8 h6 h9 h12 _x23 h4 _x36 h13 _x31
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c764 h h5 h0 h10 t h15 h6
  have h17 : ¬ p false 1 4 := fun t => c816 h t h5 h6 h15 h3 h10
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : ¬ p true 3 6 := fun t => c533 h h1 h2 _x31 h13 h18 t
  have h21 : ¬ p true 2 5 := fun t => c451 h h8 _x23 t _x31 h19 h18
  have h22 : ¬ p true 1 2 := fun t => c435 h h8 _x23 t _x31 h13 h18
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16560 h h9 h22 h2 h21 h19 t _x36 h13 h18 h8 h4 _x31)
  have h25 : ¬ p true 1 6 := fun t => c17044 h h24 h22 h21 h4 _x23 h13 _x31 t h8 _x1
  have h26 : ¬ p false 0 2 := fun t => c312 h _x5 t h0 h5 h23 h15
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h25)
  exact c17491 h _x3 h26 _x19 h15 _x14 h27 _x1 h7 h6 h16 h5 h3
theorem c17529 (_x21 : p false 5 6) (_x35 : p true 2 5) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c764 h _x8 h0 _x13 t _x21 _x17
  have h2 : ¬ p false 1 4 := fun t => c816 h t _x8 _x17 _x21 _x15 _x13
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  exact c451 h _x27 _x23 _x35 _x31 h4 h3
theorem c17530 (_x30 : p true 1 4) (_x10 : p false 1 5) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x25 : p true 0 4) (_x23 : p true 0 2) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 6 := fun t => c585 h _x25 _x24 t _x42 _x31 _x30
  have h2 : ¬ p true 4 6 := fun t => c451 h _x27 _x23 _x35 _x31 _x30 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  exact c762 h _x10 h0 _x13 h4 h3 _x17
theorem c17531 (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17521 h t _x5 _x23 _x36 _x19 _x31)
  have h6 : ¬ p false 0 6 := fun t => c378 h t _x5 h5 h4 h0 h2
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : ¬ p false 2 5 := fun t => c17528 h t _x3 _x1 _x5 _x23 _x36 _x19 _x31
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p false 5 6 := fun t => c17529 h t h15 h7 h5 h9 _x23 h4 h2 _x31
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c1069 h _x1 _x3 h10 h6 t h14 _x19 h16)
  have h19 : ¬ p true 1 4 := fun t => c17530 h t h18 h17 h15 h13 h7 h5 h9 h11 _x23 _x31
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c832 h h18 h20 h9 h2 t h5
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : ¬ p true 1 6 := fun t => c581 h h11 h13 h22 t _x31 h12
  have h24 : ¬ p true 4 6 := fun t => c533 h h13 h1 _x31 h12 t h22
  have h25 : ¬ p true 3 4 := fun t => c535 h h11 h1 _x31 h17 h22 t
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h24)
  have h28 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h25)
  exact c17478 h h5 h16 h28 h26 _x1 h27 h10 _x5 h4 h2 _x19
theorem c17532 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c348 h _x5 _x3 _x8 h0 _x15 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p false 0 6 := fun t => c378 h t _x5 _x17 _x8 h0 _x15
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p false 0 2 := fun t => c90 h _x5 t _x13 _x9 _x8 _x17
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c1074 h _x1 h6 _x4 h3 t _x14 _x19 h1)
  have h8 : ¬ p false 3 6 := fun t => c368 h _x5 _x3 t _x15 h0 h7
  have h9 : ¬ p false 2 3 := fun t => c118 h _x5 _x3 t _x13 _x9 h7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  exact c633 h h4 _x23 h11 h10 h2 h5
theorem c17533 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c17531 h t _x1 _x5 _x23 _x36 _x19 _x31)
  have h5 : ¬ p false 5 6 := fun t => c348 h _x5 h4 h3 h0 h1 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17521 h t _x5 _x23 _x36 _x19 _x31)
  have h8 : ¬ p false 0 6 := fun t => c378 h t _x5 h7 h3 h0 h1
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h15 : ¬ p false 1 4 := fun t => c17532 h t _x14 h4 _x1 h7 h11 h12 _x5 _x23 h3 h1 _x19
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c457 h h13 _x23 h14 h6 t h16
  have h18 : ¬ p true 4 6 := fun t => c451 h h9 _x23 h14 _x31 h16 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : ¬ p false 0 2 := fun t => c338 h _x5 t h1 h19 h3 h7
  have h22 : ¬ p false 3 4 := fun t => c17478 h h7 h5 t h19 _x1 h20 h12 _x5 h3 h1 _x19
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c1074 h _x1 h21 h12 h8 t _x14 _x19 h5)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h25 : ¬ p false 3 6 := fun t => c368 h _x5 h4 t h1 h0 h23
  have h26 : ¬ p true 3 6 := fun t => c655 h h13 _x23 h14 h6 t h24
  exact c18 h h25 h26
theorem c17534 (_x1 : ¬ p false 0 1) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17521 h t _x5 _x23 _x36 _x19 _x31)
  have h5 : ¬ p false 0 6 := fun t => c378 h t _x5 h4 h3 h0 h1
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c17531 h t _x1 _x5 _x23 _x36 _x19 _x31)
  have h14 : ¬ p false 5 6 := fun t => c348 h _x5 h13 h3 h0 h1 t
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c17533 h t _x1 _x5 _x23 _x36 _x19 _x31)
  have h17 : ¬ p false 1 6 := fun t => c352 h _x5 h13 h3 t h1 h16
  have h18 : ¬ p false 1 4 := fun t => c110 h _x5 h13 h3 t h8 h16
  have h19 : ¬ p true 0 3 := fun t => c17527 h h15 h16 t h12 h6 h4 h7 h10 _x23 h2 _x36 h11 _x31
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h22 : ¬ p true 1 2 := fun t => c441 h h10 _x23 t h20 h15 h11
  have h23 : ¬ p true 2 5 := fun t => c457 h h10 _x23 t h15 h20 h21
  have h24 : ¬ p true 3 4 := fun t => c17044 h t h22 h23 h2 _x23 h11 _x31 h20 h6 _x1
  have h25 : ¬ p true 3 5 := fun t => c17500 h h12 h19 h23 h22 h20 h15 t h7 h10 h2 _x36 h11
  exact c1441 h h22 h7 h23 _x36 h19 h2 h24 h25
theorem c17535 (_x3 : p false 0 3) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c26 h _x5 _x1 h0 _x13 t _x17
  have h2 : ¬ p false 3 6 := fun t => c270 h _x5 _x1 h0 _x15 t _x17
  have h3 : ¬ p false 0 6 := fun t => c378 h t _x5 _x17 _x8 h0 _x15
  have h4 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t _x15 _x14 _x17
  have h5 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t _x13 _x14 _x17
  exact c2013 h h2 h4 _x4 h5 _x19 h1 h3 _x8 _x3 _x5 h0
theorem c17536 (_x5 : p false 0 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 4 := fun t => c17462 h t _x5 _x23 _x36 _x19 _x31
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c17494 h t _x5 _x23 _x36 _x19 _x31
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17521 h t _x5 _x23 _x36 _x19 _x31)
  have h10 : ¬ p false 0 6 := fun t => c378 h t _x5 h9 h2 h0 h3
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c17534 h t _x5 _x23 _x36 _x19 _x31)
  have h13 : ¬ p false 3 6 := fun t => c270 h _x5 h12 h0 h3 t h9
  have h14 : ¬ p false 3 4 := fun t => c26 h _x5 h12 h0 h8 t h9
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : ¬ p true 2 5 := fun t => c651 h h11 _x23 t h4 h16 h15
  have h18 : ¬ p true 0 1 := fun t => c531 h h11 t _x31 h4 h16 h15
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : ¬ p false 0 3 := fun t => c17535 h t h19 h12 h9 h8 h5 _x5 h2 h3 _x19
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c581 h h6 h21 h15 t _x31 h4
  have h23 : ¬ p true 1 2 := fun t => c81 h h21 _x23 t _x31 h4 h16
  have h24 : ¬ p true 5 6 := fun t => c17502 h h17 t h12 h21 h7 h6 _x5 _x23 h1 _x36 h4 _x31
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h27 : ¬ p false 2 3 := fun t => c298 h _x5 h12 h25 h3 t h9
  have h28 : ¬ p false 1 4 := fun t => c396 h _x5 h12 t h8 h3 h26
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c12 h h27 t)
  have h30 : p true 1 4 := Classical.byContradiction (fun t => c9 h h28 t)
  have h31 : ¬ p true 3 5 := fun t => c89 h h6 _x23 h29 t _x31 h30
  have h32 : ¬ p true 0 5 := fun t => c87 h t _x23 h29 h16 h30 _x31
  exact c1355 h h18 h23 h1 h22 h32 h17 h31 h24
theorem c17537 (_x11 : p false 1 6) (_x35 : ¬ p true 2 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 0 6 := fun t => c278 h t _x1 h3 _x17 _x14 h4
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 4 6 := fun t => c810 h _x11 h3 _x17 _x14 _x13 t
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c435 h h6 _x23 t _x31 h10 h12
  have h14 : ¬ p true 3 5 := fun t => c571 h h6 h7 t _x31 h1 h12
  have h15 : ¬ p true 3 6 := fun t => c583 h h9 h7 t h12 h1 _x31
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c304 h t _x1 _x11 h16 _x17 _x14
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c1013 h h17 _x3 h8 h5 _x9 t _x19 h11)
  have h19 : ¬ p false 5 6 := fun t => c754 h _x11 h0 _x13 h18 _x17 t
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c563 h h6 h7 t h1 _x31 h20
  have h22 : ¬ p true 2 4 := fun t => c443 h h6 _x23 t h1 _x31 h20
  exact c1437 h h13 h22 _x35 _x36 h2 h21 h14 h15
theorem c17538 (_x28 : p true 1 2) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c435 h _x27 _x23 _x28 _x31 _x40 t
  have h2 : ¬ p true 5 6 := fun t => c431 h _x27 _x23 _x28 _x30 _x40 t
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  exact c764 h _x8 h0 _x13 h3 h4 _x17
theorem c17539 (_x35 : ¬ p true 2 5) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 0 6 := fun t => c278 h t _x1 h2 _x17 _x14 h3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 1 2 := fun t => c17538 h t h6 h5 _x13 _x17 _x23 h2 h0 _x31
  have h8 : ¬ p false 0 4 := fun t => c42 h t _x1 h2 _x17 _x14 _x13
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : ¬ p false 1 6 := fun t => c17537 h t _x35 _x9 _x1 _x3 _x13 _x14 _x17 _x23 _x36 _x19 _x31
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c447 h h5 _x23 t h0 _x31 h12
  have h14 : ¬ p true 3 6 := fun t => c581 h h9 h10 t h12 _x31 h0
  have h15 : ¬ p true 3 5 := fun t => c575 h h5 h10 t h0 h6 h12
  have h16 : ¬ p true 3 4 := fun t => c567 h h5 h10 t h0 _x31 h12
  exact c1437 h h7 h13 _x35 _x36 h1 h16 h15 h14
theorem c17540 (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 0 6 := fun t => c278 h t _x1 h1 _x17 _x14 h2
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c17539 h t _x9 _x1 _x3 _x13 _x14 _x17 _x23 _x36 _x19 _x31)
  have h8 : ¬ p true 1 6 := fun t => c455 h h4 _x23 h7 h5 h6 t
  have h9 : ¬ p true 4 6 := fun t => c451 h h4 _x23 h7 _x31 h6 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  exact c810 h h10 h1 _x17 _x14 _x13 h11
theorem c17541 (_x35 : p true 2 5) (_x41 : p true 4 6) (_x9 : p false 1 4) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c453 h _x25 _x23 _x35 _x31 t _x41
  have h1 : ¬ p true 3 6 := fun t => c653 h _x24 _x23 _x35 _x40 _x41 t
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c830 h h2 _x9 _x13 _x14 _x17 h3
theorem c17542 (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 4 := fun t => c641 h _x24 _x23 t _x40 _x42 _x39
  have h1 : ¬ p true 2 3 := fun t => c631 h _x26 _x23 t _x39 _x41 _x40
  have h2 : ¬ p true 1 4 := fun t => c583 h _x26 _x24 _x39 _x41 t _x31
  have h3 : ¬ p true 1 6 := fun t => c581 h _x25 _x24 _x39 t _x31 _x40
  have h4 : ¬ p true 0 1 := fun t => c533 h _x24 t _x31 _x40 _x41 _x39
  exact c1202 h h4 _x29 h2 h3 h1 h0 _x35 _x36
theorem c17543 (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : ¬ p false 0 6 := fun t => c278 h t _x1 h4 _x17 _x14 h5
  have h8 : ¬ p false 0 4 := fun t => c42 h t _x1 h4 _x17 _x14 _x13
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c17540 h t _x1 _x3 _x13 _x14 _x17 _x23 _x36 _x19 _x31)
  have h12 : ¬ p false 4 6 := fun t => c812 h h11 h4 _x17 _x14 h5 t
  have h13 : ¬ p false 5 6 := fun t => c816 h h11 h4 _x17 t h5 _x13
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h16 : ¬ p true 1 2 := fun t => c435 h h9 _x23 t _x31 h6 h14
  have h17 : ¬ p true 2 5 := fun t => c17541 h t h14 h11 h10 h0 _x13 _x14 _x17 _x23 h6 _x31
  have h18 : ¬ p true 3 6 := fun t => c17542 h t h17 h15 h14 h10 h0 h2 _x23 h3 _x36 h6 _x31
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c830 h t h11 _x13 _x14 _x17 h19
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 2 4 := fun t => c447 h h9 _x23 t h6 _x31 h21
  have h23 : ¬ p true 3 4 := fun t => c567 h h9 h0 t h6 _x31 h21
  have h24 : ¬ p true 3 5 := fun t => c573 h h10 h0 t _x31 h21 h14
  exact c1437 h h16 h22 h17 _x36 h3 h23 h24 h18
theorem c17544 (_x9 : p false 1 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 4 6 := fun t => c812 h _x9 h0 _x17 _x14 h1 t
  have h3 : ¬ p false 5 6 := fun t => c816 h _x9 h0 _x17 t h1 _x13
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : ¬ p true 2 4 := fun t => c417 h _x23 _x22 _x31 h5 h4 t
  have h7 : ¬ p true 3 6 := fun t => c533 h _x24 _x22 _x31 _x40 h4 t
  have h8 : ¬ p true 3 4 := fun t => c537 h _x24 _x22 _x31 h5 h4 t
  exact c17524 h _x9 h8 h7 h5 _x14 _x24 _x17 h6 _x25 _x23 _x29 _x36 _x31
theorem c17545 (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c437 h _x25 _x23 t _x31 _x42 _x41
  have h1 : ¬ p true 3 4 := fun t => c537 h _x24 _x22 _x31 _x42 _x41 t
  have h2 : ¬ p true 3 5 := fun t => c525 h _x24 _x22 _x30 _x41 _x42 t
  have h3 : ¬ p true 2 5 := fun t => c405 h _x23 _x22 _x30 _x41 _x42 t
  exact c1437 h h0 _x34 h3 _x36 _x29 h1 h2 _x39
theorem c17546 (_x37 : ¬ p true 3 4) (_x21 : p false 5 6) (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 1 6 := fun t => c754 h t h0 _x13 h1 _x17 _x21
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 3 5 := fun t => c573 h _x25 _x24 t _x31 h3 _x41
  have h5 : ¬ p true 2 5 := fun t => c453 h _x25 _x23 t _x31 h3 _x41
  have h6 : ¬ p true 1 2 := fun t => c439 h _x26 _x23 t h3 _x41 _x40
  exact c1437 h h6 _x34 h5 _x36 _x29 _x37 h4 _x39
theorem c17547 (_x34 : ¬ p true 2 4) (_x20 : ¬ p false 4 6) (_x41 : p true 4 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p false 0 1 := fun t => c17543 h t _x3 _x13 _x14 _x17 _x23 _x36 _x19 _x31
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c533 h h2 h4 _x31 h1 _x41 t
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h8 : ¬ p false 1 4 := fun t => c17544 h t h7 h4 h2 _x13 _x14 _x17 _x23 h6 _x36 h1 _x31
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h13 : ¬ p true 5 6 := fun t => c17545 h t _x34 h5 _x41 h9 h7 h4 h2 _x23 h6 _x36 _x31
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c17546 h t h14 _x34 h5 _x41 h7 h2 _x13 _x17 h11 _x23 h6 _x36 h1 _x31)
  have h16 : ¬ p true 1 6 := fun t => c569 h h11 h2 h15 _x41 t _x31
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c802 h h17 h12 t _x13 _x14 h14
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c1033 h h3 t _x3 h10 h8 h18 _x19 _x20)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c1018 h h3 _x3 h10 t h8 h18 _x19 _x20)
  exact c310 h h20 h19 h0 h12 _x17 h14
theorem c17548 (_x20 : ¬ p false 4 6) (_x41 : p true 4 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p false 0 1 := fun t => c17543 h t _x3 _x13 _x14 _x17 _x23 _x36 _x19 _x31
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h7 : ¬ p false 1 4 := fun t => c17544 h t h6 h5 h3 _x13 _x14 _x17 _x23 h2 _x36 h1 _x31
  have h8 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c17547 h t _x20 _x41 _x3 _x13 _x14 _x17 _x23 _x36 _x19 _x31)
  have h12 : ¬ p true 1 6 := fun t => c449 h h9 _x23 h11 _x41 t _x31
  have h13 : ¬ p true 5 6 := fun t => c417 h _x23 h5 _x31 t _x41 h11
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : ¬ p false 3 4 := fun t => c802 h h14 h10 t _x13 _x14 h15
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c1033 h h4 t _x3 h8 h7 h16 _x19 _x20)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1018 h h4 _x3 h8 t h7 h16 _x19 _x20)
  exact c310 h h18 h17 h0 h10 _x17 h15
theorem c17549 (_x41 : p true 4 6) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p false 0 1 := fun t => c17543 h t _x3 _x13 _x14 _x17 _x23 _x36 _x19 _x31
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h h4 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h4)
  have h7 : ¬ p false 1 4 := fun t => c17544 h t h6 h5 h3 _x13 _x14 _x17 _x23 h2 _x36 h1 _x31
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h12 : ¬ p true 3 6 := fun t => c533 h h3 h5 _x31 h1 _x41 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c17548 h t _x41 _x3 _x13 _x14 _x17 _x23 _x36 _x19 _x31)
  have h14 : ¬ p false 1 6 := fun t => c810 h t h11 _x17 _x14 _x13 h13
  have h15 : ¬ p false 5 6 := fun t => c764 h h11 h0 _x13 h13 t _x17
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : ¬ p true 2 4 := fun t => c429 h _x23 h5 h16 h17 h1 t
  have h19 : ¬ p true 3 4 := fun t => c565 h h10 h3 t h8 h16 h17
  have h20 : ¬ p true 1 2 := fun t => c439 h h10 _x23 t h16 _x41 h1
  exact c17525 h h16 h20 h8 h19 h12 h17 h3 h18 h6 _x23 h2 _x36
theorem c17550 (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p false 0 1 := fun t => c17543 h t _x3 _x13 _x14 _x17 _x23 _x36 _x19 _x31
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h7)
  have h10 : ¬ p false 1 4 := fun t => c17544 h t h9 h8 h6 _x13 _x14 _x17 _x23 h3 _x36 h5 _x31
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c17549 h t _x3 _x13 _x14 _x17 _x23 _x36 _x19 _x31
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c810 h t h4 _x17 _x14 _x13 h13
  have h15 : ¬ p false 5 6 := fun t => c764 h h4 h0 _x13 h13 t _x17
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : ¬ p true 2 4 := fun t => c429 h _x23 h8 h16 h17 h5 t
  have h19 : ¬ p true 3 6 := fun t => c581 h h9 h6 t h16 _x31 h5
  have h20 : ¬ p true 3 4 := fun t => c565 h h2 h6 t h11 h16 h17
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c17525 h h16 t h11 h20 h19 h17 h6 h18 h9 _x23 h3 _x36)
  exact c441 h h9 _x23 h21 h16 h17 h5
theorem c17551 (_x22 : p true 0 1) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c441 h _x25 _x23 t _x32 _x42 _x40
  have h1 : ¬ p true 0 3 := fun t => c17527 h _x42 _x14 t _x22 _x27 _x17 _x34 _x25 _x23 _x29 _x36 _x40 _x31
  have h2 : ¬ p true 3 5 := fun t => c17500 h _x22 h1 _x35 h0 _x32 _x42 t _x34 _x25 _x29 _x36 _x40
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c1439 h h0 _x34 _x35 _x36 h1 _x29 h2 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c1441 h h0 _x34 _x35 _x36 h1 _x29 t h2)
  exact c531 h _x27 _x22 _x31 _x40 h4 h3
theorem c17552 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c17550 h t _x13 _x14 _x17 _x23 _x36 _x19 _x31)
  have h2 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p false 0 4 := fun t => c228 h t h1 h5 h0 h6 _x20
  have h9 : ¬ p false 1 6 := fun t => c810 h t h5 _x17 _x14 _x13 _x20
  have h10 : ¬ p false 5 6 := fun t => c764 h h5 h0 _x13 _x20 t _x17
  have h11 : ¬ p false 0 6 := fun t => c226 h t h1 h5 h0 _x13 _x20
  have h12 : ¬ p false 1 4 := fun t => c812 h t h5 _x17 _x14 h6 _x20
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h18 : ¬ p true 2 4 := fun t => c445 h h3 _x23 t h17 h14 h15
  have h19 : ¬ p true 2 5 := fun t => c457 h h13 _x23 t h15 h14 h17
  have h20 : ¬ p true 0 1 := fun t => c17551 h t h19 h18 h16 h15 h14 h13 _x14 _x17 _x23 h4 _x36 h7 _x31
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c148 h h1 h21 h0 _x13 _x20 t
  have h23 : ¬ p false 3 4 := fun t => c152 h h1 h21 h0 h6 _x20 t
  exact c1824 h h8 h12 h23 _x19 h11 h9 h22 h10
theorem c17553 (_x37 : p true 3 4) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 6 := fun t => c601 h _x26 _x25 _x37 t _x32 _x31
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c16569 h _x32 _x35 _x28 _x23 t h0 _x37 _x36 _x40 _x27 _x29 _x31)
  exact c599 h _x27 _x25 _x37 h1 _x31 _x32
theorem c17554 (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x25 : p true 0 4) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1440 h _x28 _x34 _x35 _x36 t _x29 _x37 _x39)
  exact c17525 h _x32 _x28 _x30 _x37 _x39 _x42 h0 _x34 _x25 _x23 _x29 _x36
theorem c17555 (_x1 : p false 0 1) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 0 6 := fun t => c278 h t _x1 h0 _x17 _x14 h1
  have h3 : ¬ p false 0 4 := fun t => c42 h t _x1 h0 _x17 _x14 _x13
  have h4 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t h1 _x14 _x17
  have h5 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t _x13 _x14 _x17
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h10 : ¬ p true 1 2 := fun t => c435 h h6 _x23 t _x31 _x40 _x41
  have h11 : ¬ p true 2 5 := fun t => c451 h h6 _x23 t _x31 h9 _x41
  have h12 : ¬ p true 3 4 := fun t => c17553 h t h11 h10 h8 h7 h6 _x26 _x23 _x29 _x36 _x40 _x31
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c17554 h t h12 h11 h10 h9 h8 h7 _x42 _x34 _x23 _x29 _x36)
  have h14 : ¬ p true 0 3 := fun t => c583 h _x26 t h13 _x41 h9 _x31
  have h15 : ¬ p true 3 5 := fun t => c591 h h6 h7 h9 _x31 t h13
  exact c1441 h h10 _x34 h11 _x36 h14 _x29 h12 h15
theorem c17556 (_x39 : p true 3 6) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c583 h _x26 t _x39 _x41 _x30 _x31
  have h1 : ¬ p true 3 5 := fun t => c529 h _x25 _x22 _x31 t _x39 _x41
  have h2 : ¬ p true 3 4 := fun t => c601 h _x26 _x25 t _x39 _x32 _x31
  exact c1441 h _x28 _x34 _x35 _x36 h0 _x29 h2 h1
theorem c17557 (_x32 : p true 1 6) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 1 := fun t => c17555 h t _x42 _x34 _x41 _x3 _x13 _x14 _x17 _x26 _x23 _x29 _x36 _x40 _x31
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h0)
  have h2 : ¬ p true 1 2 := fun t => c437 h h1 _x23 t _x31 _x42 _x41
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h0 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 2 5 := fun t => c453 h h1 _x23 t _x31 _x32 _x41
  have h7 : ¬ p true 0 6 := fun t => c17551 h h3 h6 _x34 t _x42 _x32 h1 _x14 _x17 _x23 _x29 _x36 _x40 _x31
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c230 h h8 _x3 h4 t _x13 h5
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c17556 h t h10 h6 _x32 h2 h1 h3 _x34 _x41 _x26 _x29 _x36 _x31
  have h12 : ¬ p true 0 3 := fun t => c17545 h _x42 _x34 h11 _x41 h10 h1 h3 t _x23 _x29 _x36 _x31
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c1439 h h2 _x34 h6 _x36 h12 _x29 t h11)
  exact c17500 h h3 h12 h6 h2 _x32 _x42 h13 _x34 h1 _x29 _x36 _x40
theorem c17558 (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x27 : p true 0 6) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c405 h _x23 _x22 _x30 _x41 _x42 t
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16560 h _x34 _x28 _x22 h0 _x30 t _x36 _x40 _x41 _x27 _x29 _x31)
  have h2 : ¬ p true 3 6 := fun t => c531 h _x27 _x22 _x31 _x40 h1 t
  have h3 : ¬ p true 3 5 := fun t => c515 h _x27 _x22 _x30 h1 t _x42
  exact c1439 h _x28 _x34 h0 _x36 _x24 _x29 h3 h2
theorem c17559 (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 0 1 := fun t => c17555 h t _x42 _x34 _x41 _x3 _x13 _x14 _x17 _x26 _x23 _x29 _x36 _x40 _x31
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h h2 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h2)
  have h5 : ¬ p true 1 2 := fun t => c437 h h4 _x23 t _x31 _x42 _x41
  have h6 : ¬ p true 1 6 := fun t => c17557 h t _x42 _x34 _x41 _x3 _x13 _x14 _x17 _x26 _x23 _x29 _x36 _x40 _x31
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c364 h t _x3 _x17 _x14 h0 h7
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c17527 h _x42 _x14 t h3 h9 _x17 _x34 h4 _x23 _x29 _x36 _x40 _x31
  have h11 : ¬ p true 1 4 := fun t => c17558 h t h10 h9 h5 h3 _x42 _x34 _x41 _x23 _x29 _x36 _x40 _x31
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c830 h h7 h12 _x13 _x14 _x17 t
  have h14 : ¬ p false 3 4 := fun t => c838 h h7 h12 t _x17 _x14 h1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  exact c531 h h9 h3 _x31 _x40 h16 h15
theorem c17560 (_x34 : ¬ p true 2 4) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c17552 h t _x13 _x14 _x17 _x23 _x36 _x19 _x31
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c17550 h t _x13 _x14 _x17 _x23 _x36 _x19 _x31)
  have h4 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 5 6 := fun t => c17559 h t _x34 h2 h3 _x13 _x14 _x17 h5 _x23 h6 _x36 h9 _x31
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c346 h t h3 h7 h0 _x14 h11
  have h13 : ¬ p false 0 1 := fun t => c272 h h3 t h0 h8 h11 _x17
  have h14 : ¬ p false 1 4 := fun t => c816 h t h7 _x17 h11 h8 _x13
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h18 : ¬ p true 1 2 := fun t => c435 h h15 _x23 t _x31 h9 h2
  have h19 : ¬ p true 2 5 := fun t => c17529 h h11 t h15 _x17 _x13 _x23 h7 h8 _x31
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16560 h _x34 h18 h16 h19 h17 t _x36 h9 h2 h15 h6 _x31)
  have h21 : ¬ p true 1 6 := fun t => c17044 h h20 h18 h19 h6 _x23 h9 _x31 t h15 h13
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 0 2 := fun t => c336 h h3 t _x14 h11 h22 h7
  have h24 : ¬ p false 3 4 := fun t => c802 h h22 h7 t _x13 _x14 h11
  exact c1023 h h13 h23 h4 h12 h14 h24 _x19 h1
theorem c17561 (_x13 : p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c17550 h t _x13 _x14 _x17 _x23 _x36 _x19 _x31)
  have h7 : ¬ p false 4 6 := fun t => c17552 h t _x13 _x14 _x17 _x23 _x36 _x19 _x31
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c17560 h t _x13 _x14 _x17 _x23 _x36 _x19 _x31)
  have h10 : ¬ p true 1 6 := fun t => c449 h h2 _x23 h9 h8 t _x31
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 0 1 := fun t => c300 h h6 t h11 h5 _x14 _x17
  have h13 : ¬ p false 0 6 := fun t => c364 h t h6 _x17 _x14 h0 h11
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h15 : ¬ p true 5 6 := fun t => c417 h _x23 h14 _x31 t h8 h9
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c816 h t h4 _x17 h16 h5 _x13
  have h18 : ¬ p false 0 2 := fun t => c336 h h6 t _x14 h16 h11 h4
  have h19 : ¬ p false 3 4 := fun t => c802 h h11 h4 t _x13 _x14 h16
  exact c1023 h h12 h18 h1 h13 h17 h19 _x19 h7
theorem c17562 (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c1019 h _x1 t _x5 _x6 _x9 _x13 _x19 _x20)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c1024 h _x1 t _x5 _x6 _x9 _x13 _x19 _x20)
  exact c336 h h0 h1 _x14 _x21 _x11 _x8
theorem c17563 (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c17562 h t _x1 _x6 _x20 _x21 _x11 _x13 _x14 _x5 _x8 _x19)
  have h1 : ¬ p false 3 4 := fun t => c838 h _x11 h0 t _x17 _x14 _x15
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c15125 h h0 _x6 _x14 _x5 _x11 _x17 _x1 _x15 t _x19 _x13 _x8)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c1017 h _x1 t _x5 _x6 _x13 h1 _x19 _x20)
  exact c336 h h3 h2 _x14 _x21 _x11 _x8
theorem c17564 (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17563 h t _x6 _x20 _x21 _x11 _x13 _x14 _x17 _x5 _x8 _x15 _x19)
  have h2 : ¬ p false 0 3 := fun t => c272 h t h1 h0 _x15 _x21 _x17
  have h3 : ¬ p false 0 2 := fun t => c280 h t h1 _x8 _x17 _x21 _x15
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c1012 h h3 h2 _x5 _x6 _x13 t _x19 _x20)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c1014 h h3 h2 _x5 _x6 t _x13 _x19 _x20)
  exact c838 h _x11 h5 h4 _x17 _x14 _x15
theorem c17565 (_x20 : ¬ p false 4 6) (_x21 : p false 5 6) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c17564 h t _x20 _x19 _x21 _x11 _x13 _x14 _x17 _x5 _x8 _x15)
  have h2 : ¬ p false 0 1 := fun t => c278 h h1 t _x8 _x17 _x14 _x15
  have h3 : ¬ p false 0 3 := fun t => c364 h h1 t _x17 _x14 h0 _x11
  have h4 : ¬ p false 0 2 := fun t => c310 h h1 t h0 _x8 _x17 _x21
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c1034 h h2 h4 h3 _x5 t _x13 _x19 _x20)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c1032 h h2 h4 h3 _x5 _x13 t _x19 _x20)
  exact c838 h _x11 h5 h6 _x17 _x14 _x15
theorem c17566 (_x6 : p false 0 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c812 h t _x8 _x17 _x14 _x15 _x20
  have h2 : ¬ p false 3 4 := fun t => c766 h _x11 h0 _x14 _x17 t _x20
  have h3 : ¬ p false 0 1 := fun t => c278 h _x6 t _x8 _x17 _x14 _x15
  have h4 : ¬ p false 0 3 := fun t => c364 h _x6 t _x17 _x14 h0 _x11
  have h5 : ¬ p false 0 2 := fun t => c310 h _x6 t h0 _x8 _x17 _x21
  exact c17105 h _x17 h5 _x20 h1 h4 _x21 h2 _x6 _x15 _x8 h3
theorem c17567 (_x1 : ¬ p false 0 1) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c1026 h _x1 t _x5 _x6 _x9 _x13 _x16 _x19)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c1021 h _x1 t _x5 _x6 _x9 _x13 _x16 _x19)
  exact c336 h h1 h0 _x14 _x21 _x11 _x8
theorem c17568 (_x21 : p false 5 6) (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c17565 h t _x21 _x19 _x15 _x11 _x13 _x14 _x17 _x5 _x8)
  have h2 : ¬ p false 3 4 := fun t => c766 h _x11 h0 _x14 _x17 t h1
  have h3 : ¬ p false 1 4 := fun t => c812 h t _x8 _x17 _x14 _x15 h1
  have h4 : ¬ p false 0 6 := fun t => c17566 h t h1 _x21 _x11 _x14 _x17 _x8 _x15
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c17567 h t h4 h3 h2 _x21 _x11 _x13 _x14 _x5 _x8 _x19)
  have h6 : ¬ p false 0 3 := fun t => c272 h t h5 h0 _x15 _x21 _x17
  have h7 : ¬ p false 0 2 := fun t => c280 h t h5 _x8 _x17 _x21 _x15
  exact c1016 h h7 h6 _x5 h4 h3 _x13 h2 _x19
theorem c17569 (_x41 : p true 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c17561 h t _x14 _x17 _x23 _x36 _x19 _x31
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 1 6 := fun t => c449 h h3 _x23 h1 _x41 t _x31
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c17568 h t h9 _x19 h6 h5 h0 _x14 _x17 h2
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c417 h _x23 t _x31 h11 _x41 h1
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c278 h t h13 h5 _x17 _x14 h6
  have h15 : ¬ p false 0 3 := fun t => c300 h t h13 h9 h6 _x14 _x17
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : ¬ p true 1 4 := fun t => c443 h h16 _x23 h1 t _x31 h11
  have h19 : ¬ p true 3 6 := fun t => c641 h h17 _x23 h1 h7 h11 t
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : ¬ p false 4 6 := fun t => c812 h h20 h5 _x17 _x14 h6 t
  have h23 : ¬ p false 3 4 := fun t => c838 h h9 h20 t _x17 _x14 h6
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c14769 h h21 h15 h14 h23 h22 _x14 t h0 h6 h13 h20 h5)
  exact c304 h h24 h13 h9 h21 _x17 _x14
theorem c17570 (_x42 : p true 5 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c17569 h t _x14 _x17 _x23 _x36 _x19 _x31
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c812 h t h3 _x17 _x14 h1 h5
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 2 4 := fun t => c17561 h t _x14 _x17 _x23 _x36 _x19 _x31
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c445 h h11 _x23 h9 h7 t _x42
  have h13 : ¬ p true 0 6 := fun t => c443 h t _x23 h9 h7 _x31 _x42
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h16 : ¬ p false 3 4 := fun t => c766 h h14 h0 _x14 _x17 t h5
  have h17 : ¬ p false 0 1 := fun t => c278 h h15 t h3 _x17 _x14 h1
  have h18 : ¬ p false 0 3 := fun t => c364 h h15 t _x17 _x14 h0 h14
  have h19 : ¬ p false 0 2 := fun t => c334 h h15 t _x14 _x17 h3 h14
  exact c1036 h h17 h19 h18 h10 h6 h8 h16 _x19
theorem c17571 (_x14 : p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p false 2 4 := fun t => c17561 h t _x14 _x17 _x23 _x36 _x19 _x31
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c17569 h t _x14 _x17 _x23 _x36 _x19 _x31
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c812 h t h3 _x17 _x14 h4 h9
  have h11 : ¬ p true 5 6 := fun t => c17570 h t _x14 _x17 _x23 _x36 _x19 _x31
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c17568 h h12 t _x19 h4 h3 h6 _x14 _x17 h1
  have h14 : ¬ p false 3 4 := fun t => c776 h h3 h0 _x14 h12 h9 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p true 0 6 := fun t => c447 h t _x23 h7 h5 _x31 h15
  have h17 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h16)
  have h18 : ¬ p false 0 1 := fun t => c278 h h17 t h3 _x17 _x14 h4
  have h19 : ¬ p false 0 3 := fun t => c346 h h17 t h3 h0 _x14 h12
  have h20 : ¬ p false 0 2 := fun t => c310 h h17 t h0 h3 _x17 h12
  exact c17105 h _x17 h20 h9 h10 h19 h12 h14 h17 h4 h3 h18
theorem c17572 (_x24 : p true 0 3) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c67 h _x24 _x22 _x31 _x40 _x34 t
  have h1 : ¬ p true 3 5 := fun t => c93 h _x24 _x23 _x34 _x30 _x31 t
  have h2 : ¬ p true 3 4 := fun t => c61 h _x24 _x22 _x31 _x35 _x34 t
  exact c1738 h _x29 h0 h2 h1 _x27 _x36 _x41 _x42
theorem c17573 (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x41 : ¬ p true 4 6) (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c1758 h _x24 _x29 t _x37 _x27 _x36 _x41 _x42)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c1748 h _x24 _x29 _x37 t _x27 _x36 _x41 _x42)
  exact c63 h h0 h1 _x31 h3 h2 _x34
theorem c17574 (_x30 : p true 1 4) (_x32 : p true 1 6) (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 5 6 := fun t => c429 h _x23 h0 _x32 t _x40 _x34
  have h2 : ¬ p true 0 6 := fun t => c447 h t _x23 _x34 _x40 _x31 _x32
  have h3 : ¬ p true 4 6 := fun t => c449 h _x26 _x23 _x34 t _x32 _x31
  have h4 : ¬ p true 0 3 := fun t => c17572 h t _x30 h1 h2 h3 h0 _x34 _x35 _x23 _x29 _x36 _x40 _x31
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c17573 h t h4 h1 h2 h3 _x1 _x34 _x29 _x36 _x31)
  have h6 : ¬ p true 2 3 := fun t => c87 h _x26 _x23 t h5 _x30 _x31
  have h7 : ¬ p true 3 5 := fun t => c53 h _x23 h0 _x30 h5 t _x35
  exact c1753 h h4 _x29 h6 h7 h2 _x36 h3 h1
theorem c17575 (_x9 : p false 1 4) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c748 h _x9 h0 t _x17 _x21 _x20
  have h2 : ¬ p false 3 4 := fun t => c786 h _x9 h0 _x15 _x21 _x17 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  exact c69 h _x23 _x22 _x31 _x40 h4 h3
theorem c17576 (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1755 h _x24 _x29 _x33 _x38 t _x32 _x36 _x42)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1752 h _x24 _x29 _x33 _x38 _x32 _x36 t _x42)
  exact c407 h h0 _x22 _x31 _x35 _x34 h1
theorem c17577 (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c87 h _x26 _x23 t _x37 _x30 _x31
  have h1 : ¬ p true 0 3 := fun t => c101 h t _x23 _x35 _x31 _x30 _x37
  have h2 : ¬ p true 3 5 := fun t => c53 h _x23 _x22 _x30 _x37 t _x35
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c17576 h t h2 h1 h0 _x32 _x22 _x34 _x35 _x29 _x36 _x31)
  have h4 : ¬ p true 4 6 := fun t => c417 h _x23 _x22 _x31 h3 t _x34
  have h5 : ¬ p true 0 6 := fun t => c443 h t _x23 _x34 _x30 _x31 h3
  exact c1756 h h1 _x29 h0 h2 h5 _x32 _x36 h4
theorem c17578 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c417 h _x23 _x22 _x31 _x42 t _x34
  have h1 : ¬ p true 0 6 := fun t => c443 h t _x23 _x34 _x30 _x31 _x42
  have h2 : ¬ p true 3 5 := fun t => c7163 h _x35 h0 _x37 _x32 _x33 _x36 _x34 _x29 _x42 _x22 _x30 t
  exact c1741 h _x29 _x33 _x37 h2 h1 _x32 _x36 h0
theorem c17579 (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c2555 h _x33 _x37 t _x36 _x32 _x22 _x40 _x34 _x42 _x27 _x23)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1740 h _x29 _x33 _x37 t _x27 _x32 _x36 _x42)
  exact c93 h h0 _x23 _x34 _x30 _x31 h1
theorem c17580 (_x33 : ¬ p true 2 3) (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c17577 h t _x32 _x30 _x22 _x34 _x35 _x26 _x23 _x29 _x36 _x31
  have h1 : ¬ p true 5 6 := fun t => c17578 h t _x33 h0 _x32 _x30 _x22 _x34 _x35 _x23 _x29 _x36 _x31
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c17579 h t h1 _x33 h0 _x32 _x30 _x22 _x34 _x23 _x29 _x36 _x40 _x31)
  have h3 : ¬ p true 4 6 := fun t => c407 h h2 _x22 _x31 _x35 _x34 t
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c13755 h t _x30 _x36 h1 h3 _x34 _x22 _x26 _x32 h0 _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c1737 h _x29 _x33 h0 t _x32 _x36 h3 h1)
  exact c93 h h4 _x23 _x34 _x30 _x31 h5
theorem c17581 (_x42 : ¬ p true 5 6) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x37 : ¬ p true 3 4) (_x32 : ¬ p true 1 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1750 h _x24 _x29 _x37 _x38 t _x32 _x36 _x42)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1747 h _x24 _x29 _x37 _x38 _x32 _x36 t _x42)
  exact c407 h h0 _x22 _x31 _x35 _x34 h1
theorem c17582 (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 4 := fun t => c764 h h1 h0 t _x20 _x21 _x17
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : ¬ p false 1 4 := fun t => c17575 h t h5 _x21 _x20 _x17 _x23 h4 _x40 _x31
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c17574 h h8 t _x1 h3 _x35 _x26 _x23 _x29 _x36 _x40 _x31
  have h10 : ¬ p true 3 4 := fun t => c17577 h t h9 h8 h5 h3 _x35 _x26 _x23 _x29 _x36 _x31
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c17580 h t h9 h8 h5 h3 _x35 _x26 _x23 _x29 _x36 _x40 _x31)
  have h12 : ¬ p true 3 5 := fun t => c63 h h6 h5 _x31 t h11 h3
  have h13 : ¬ p true 0 3 := fun t => c67 h t h5 _x31 _x40 h3 h11
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c17581 h t h13 h12 h10 h9 h5 h3 _x35 _x29 _x36 _x31)
  have h15 : ¬ p true 4 6 := fun t => c417 h _x23 h5 _x31 h14 t h3
  have h16 : ¬ p true 0 6 := fun t => c443 h t _x23 h3 h8 _x31 h14
  exact c1751 h h13 _x29 h10 h12 h16 h9 _x36 h15
theorem c17583 (_x42 : p true 5 6) (_x37 : p true 3 4) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) : False := by
  have h0 : ¬ p true 4 6 := fun t => c657 h _x24 _x23 _x35 _x42 t _x37
  have h1 : ¬ p true 3 6 := fun t => c655 h _x25 _x23 _x35 _x42 t _x37
  have h2 : ¬ p true 0 6 := fun t => c683 h t _x24 _x37 _x34 _x35 _x42
  exact c1411 h _x22 _x28 _x29 _x30 h2 _x36 h1 h0
theorem c17584 (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1409 h _x22 _x28 _x29 _x30 _x27 _x36 t _x42)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1410 h _x22 _x28 _x29 _x30 _x27 _x36 t _x42)
  exact c631 h _x26 _x23 _x33 h1 h0 _x40
theorem c17585 (_x6 : p false 0 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 0 3 := fun t => c272 h t _x1 h0 h1 _x21 _x17
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c262 h _x6 _x1 h0 t _x17 _x21
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c67 h h3 t _x31 _x40 _x34 h5
  have h7 : ¬ p true 1 2 := fun t => c117 h _x25 h3 h5 t _x31 _x40
  have h8 : ¬ p true 1 4 := fun t => c119 h _x26 h3 h5 _x34 t _x31
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c514 h _x6 _x1 h9 t _x17 _x21
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c17583 h t h11 h8 h7 h6 _x25 h3 _x34 _x35 _x23 _x29 _x36
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c17584 h t h12 h8 h7 h6 h5 _x26 _x23 _x29 _x36 _x40)
  have h14 : ¬ p true 3 6 := fun t => c733 h h13 _x26 _x35 _x34 h11 t
  have h15 : ¬ p true 4 6 := fun t => c675 h h13 h3 h5 _x35 _x40 t
  exact c1407 h h6 h7 _x29 h8 _x36 h14 h15 h12
theorem c17586 (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 4 := fun t => c764 h h1 h0 t _x20 _x21 _x17
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p false 2 3 := fun t => c748 h h5 h0 t _x17 _x21 _x20
  have h7 : ¬ p true 0 1 := fun t => c17575 h h5 t _x21 _x20 _x17 _x23 h4 _x40 _x31
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p true 1 2 := fun t => c117 h _x25 _x24 h8 t _x31 _x40
  have h10 : ¬ p true 3 6 := fun t => c723 h _x27 _x25 _x40 _x35 h8 t
  have h11 : ¬ p true 4 6 := fun t => c675 h _x27 _x24 h8 _x35 _x40 t
  have h12 : ¬ p true 5 6 := fun t => c671 h _x27 _x24 h8 h3 _x40 t
  exact c1407 h h7 h9 _x29 _x30 _x36 h10 h11 h12
theorem c17587 (_x21 : p false 5 6) (_x20 : p false 4 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 2 4 := fun t => c764 h h1 h0 t _x20 _x21 _x17
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c17582 h t _x21 _x20 _x35 _x17 _x26 _x23 _x29 _x36 _x40 _x31)
  have h6 : ¬ p false 0 3 := fun t => c272 h t h5 h0 h2 _x21 _x17
  have h7 : ¬ p false 0 4 := fun t => c508 h t h5 h1 _x17 _x21 _x20
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h10 : ¬ p false 0 6 := fun t => c17585 h t h9 h5 h4 _x21 _x35 _x17 _x26 _x23 _x29 _x36 _x40 _x31
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c447 h h11 _x23 h4 _x40 _x31 t
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c17586 h t h11 h9 h8 _x21 _x20 _x35 _x17 _x23 _x29 _x36 _x40 _x31)
  have h14 : ¬ p true 2 3 := fun t => c119 h _x26 h8 t h4 h13 _x31
  have h15 : ¬ p true 3 5 := fun t => c93 h h8 _x23 h4 h13 _x31 t
  have h16 : ¬ p true 3 4 := fun t => c101 h h8 _x23 _x35 _x31 h13 t
  have h17 : ¬ p true 5 6 := fun t => c443 h h11 _x23 h4 h13 _x31 t
  have h18 : ¬ p true 4 6 := fun t => c451 h h11 _x23 _x35 _x31 h13 t
  exact c1737 h _x29 h14 h16 h15 h12 _x36 h18 h17
theorem c17588 (_x34 : p true 2 4) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 5 6 := fun t => c17587 h t _x20 h3 _x17 h2 _x23 _x29 _x36 _x40 _x31
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p true 0 6 := fun t => c443 h t _x23 _x34 _x30 _x31 h5
  have h9 : ¬ p true 1 6 := fun t => c445 h h2 _x23 _x34 _x30 t h5
  have h10 : ¬ p true 0 1 := fun t => c17580 h _x33 h9 _x30 t _x34 h3 h2 _x23 _x29 _x36 _x40 _x31
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h8)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : ¬ p false 2 4 := fun t => c154 h h11 h12 h6 h1 t _x20
  have h14 : ¬ p false 0 4 := fun t => c156 h t h12 h6 h1 h7 _x20
  have h15 : ¬ p false 3 4 := fun t => c142 h h11 h12 h0 h1 t _x20
  have h16 : ¬ p false 1 5 := fun t => c290 h h11 h12 t _x17 h1 h7
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1785 h h14 t h13 h15 _x5 h16 _x14 h4)
  have h19 : ¬ p true 0 3 := fun t => c101 h t _x23 h3 _x31 _x30 h17
  have h20 : ¬ p false 0 3 := fun t => c234 h h11 t h1 h0 h18 _x20
  exact c3 h h20 h19
theorem c17589 (_x6 : p false 0 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 1 := fun t => c154 h _x6 t _x8 _x12 _x13 _x20
  have h4 : ¬ p false 0 3 := fun t => c226 h _x6 t _x8 h0 _x13 _x20
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h3)
  have h6 : ¬ p false 0 4 := fun t => c17144 h t _x8 h3
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h8 : ¬ p true 1 6 := fun t => c457 h h5 _x23 h2 h1 t _x30
  have h9 : ¬ p true 3 4 := fun t => c101 h h7 _x23 h2 _x31 _x30 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : ¬ p false 1 5 := fun t => c854 h h10 t _x17 _x12 _x13 _x20
  exact c13862 h h6 _x14 h4 h3 _x13 _x21 h12 h10 _x15 h11 _x8
theorem c17590 (_x3 : ¬ p false 0 3) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1069 h t _x3 _x4 _x6 _x10 _x14 _x19 _x21)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c1064 h t _x3 _x4 _x6 _x10 _x14 _x19 _x21)
  exact c160 h h1 h0 _x8 _x16 _x20 _x15
theorem c17591 (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x6 : ¬ p false 0 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c17590 h t _x4 _x16 _x10 _x6 _x21 _x20 _x14 _x8 _x15 _x19)
  have h1 : ¬ p false 0 1 := fun t => c186 h h0 t _x11 _x20 _x13 _x12
  have h2 : ¬ p false 0 2 := fun t => c216 h h0 t _x13 _x20 _x11 _x8
  exact c1074 h h1 h2 _x4 _x6 _x10 _x14 _x19 _x21
theorem c17592 (_x4 : p false 0 4) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  exact c156 h _x4 h0 _x8 _x12 _x15 _x20
theorem c17593 (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p false 2 5 := fun t => c17571 h t _x17 _x23 _x36 _x19 _x31
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p false 5 6 := fun t => c17587 h t _x20 h5 _x17 h3 _x23 h1 _x36 h0 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : ¬ p true 2 4 := fun t => c17588 h t _x33 _x30 _x20 h4 _x17 h2 _x23 h1 _x36 h0 _x31
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c17589 h t h11 h9 _x30 h6 _x20 h4 _x17 _x23 h7 h8 _x31
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c6 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c455 h h13 _x23 h5 h0 _x30 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c854 h h15 t _x17 h9 h11 _x20
  have h17 : ¬ p false 0 4 := fun t => c17592 h t h9 _x20 h7 h8
  have h18 : ¬ p false 3 4 := fun t => c17591 h h17 t h16 h15 h12 h11 h9 h6 _x20 h4 h7 h8 _x19
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c101 h t _x23 h5 _x31 _x30 h19
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 0 1 := fun t => c186 h h21 t h15 _x20 h11 h9
  have h23 : ¬ p false 0 2 := fun t => c216 h h21 t h11 _x20 h15 h7
  exact c1074 h h22 h23 h17 h12 h16 h4 _x19 h6
theorem c17594 (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 3 4 := fun t => c87 h h2 _x23 _x33 t _x30 _x31
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h11 : ¬ p true 1 6 := fun t => c457 h h10 _x23 h6 h5 t _x30
  have h12 : ¬ p true 0 3 := fun t => c121 h h10 t _x33 h6 _x31 _x30
  have h13 : ¬ p true 3 5 := fun t => c89 h h10 _x23 _x33 t _x31 _x30
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h16 : ¬ p false 0 1 := fun t => c152 h h15 t h0 h9 _x20 h4
  have h17 : ¬ p false 0 2 := fun t => c200 h h15 t h0 h14 _x20 h4
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c1074 h h16 h17 _x4 t _x10 _x14 _x19 _x21)
  have h20 : ¬ p true 4 6 := fun t => c405 h _x23 h18 _x30 t h5 h6
  have h21 : ¬ p false 2 4 := fun t => c226 h h19 h15 h8 h0 t _x20
  have h22 : p true 0 6 := Classical.byContradiction (fun t => c1751 h h12 h7 h3 h13 t h11 _x36 h20)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  exact c443 h h22 _x23 h23 _x30 _x31 h5
theorem c17595 (_x30 : p true 1 4) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 2 5 := fun t => c17571 h t _x17 _x23 _x36 _x19 _x31
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p false 5 6 := fun t => c17587 h t _x20 h6 _x17 h4 _x23 h2 _x36 h1 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c17593 h t _x30 _x20 _x17 _x23 _x36 _x19 _x31)
  have h11 : ¬ p true 3 4 := fun t => c87 h h4 _x23 h10 t _x30 _x31
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c782 h t h0 h9 _x20 h12 _x17
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c17594 h t h13 h10 _x30 h7 _x20 h5 _x23 _x36 _x19 _x31)
  have h15 : ¬ p false 0 3 := fun t => c228 h h14 t h8 h0 h9 _x20
  have h16 : ¬ p false 0 6 := fun t => c258 h t h14 h12 h8 h0 h9
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h19 : ¬ p true 2 4 := fun t => c119 h h4 h17 h10 t _x30 _x31
  have h20 : ¬ p true 0 4 := fun t => c121 h t h17 h10 h6 _x31 _x30
  have h21 : ¬ p true 0 1 := fun t => c55 h h17 t _x30 h1 h6 h10
  have h22 : ¬ p true 1 2 := fun t => c115 h h4 h17 h10 t _x30 h1
  have h23 : ¬ p true 1 6 := fun t => c359 h h18 h17 h10 h6 _x31 t
  have h24 : ¬ p true 4 6 := fun t => c451 h h18 _x23 h6 _x31 _x30 t
  exact c1305 h h21 h22 h2 h23 h20 h19 h11 h24
theorem c17596 (_x27 : p true 0 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x4 : p false 0 4) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h0 t)
  have h2 : ¬ p true 1 6 := fun t => c359 h _x27 _x24 _x33 _x35 _x31 t
  have h3 : ¬ p true 2 4 := fun t => c671 h _x27 _x24 _x33 t _x40 _x42
  have h4 : ¬ p true 3 4 := fun t => c623 h _x27 _x23 _x33 t _x40 _x42
  have h5 : ¬ p true 1 2 := fun t => c355 h _x27 _x24 _x33 t _x31 _x42
  have h6 : ¬ p true 4 6 := fun t => c675 h _x27 _x24 _x33 _x35 _x40 t
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h8 : ¬ p false 3 6 := fun t => c162 h _x4 h1 h0 t _x15 h7
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 0 1 := fun t => c287 h _x27 t _x31 _x35 _x33 h9
  have h11 : ¬ p true 0 4 := fun t => c723 h _x27 t _x40 _x35 _x33 h9
  exact c1305 h h10 h5 _x29 h2 h11 h3 h4 h6
theorem c17597 (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 h5 t)
  have h9 : ¬ p false 0 3 := fun t => c228 h _x4 t h5 h0 h6 _x20
  have h10 : ¬ p false 2 3 := fun t => c17592 h _x4 t _x20 h5 h6
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : ¬ p true 0 6 := fun t => c17596 h t h12 h11 _x4 h1 h2 _x23 h4 h6 h7 _x31
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c258 h h14 _x4 t h5 h0 h6
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c1668 h h9 h10 h15 t h3 _x14 _x19 _x21)
  have h18 : ¬ p true 0 1 := fun t => c69 h _x23 t _x31 h7 h16 h12
  have h19 : ¬ p true 1 2 := fun t => c81 h h11 _x23 t _x31 h7 h16
  have h20 : ¬ p true 4 6 := fun t => c657 h h11 _x23 h2 h1 t h16
  have h21 : ¬ p false 2 4 := fun t => c162 h _x4 h8 h5 h17 h6 t
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c1411 h h18 h19 h4 _x30 h13 _x36 t h20)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  exact c641 h h11 _x23 h23 h7 h1 h22
theorem c17598 (_x37 : p true 3 4) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c677 h _x25 _x24 _x33 _x35 _x42 t
  have h1 : ¬ p true 1 2 := fun t => c117 h _x25 _x24 _x33 t _x31 _x40
  have h2 : ¬ p true 3 6 := fun t => c633 h _x25 _x23 _x33 t _x42 _x40
  have h3 : ¬ p true 0 1 := fun t => c69 h _x23 t _x31 _x40 _x37 _x33
  have h4 : ¬ p true 0 6 := fun t => c715 h t _x25 _x37 _x33 _x35 _x42
  exact c1411 h h3 h1 _x29 _x30 h4 _x36 h2 h0
theorem c17599 (_x3 : ¬ p false 0 3) (_x33 : p true 2 3) (_x6 : p false 0 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 2 5 := fun t => c17571 h t _x17 _x23 _x36 _x19 _x31
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h7 : ¬ p false 5 6 := fun t => c17587 h t _x20 h6 _x17 h5 _x23 h3 _x36 h1 _x31
  have h8 : ¬ p true 1 4 := fun t => c17595 h t _x20 _x17 _x23 _x36 _x19 _x31
  have h9 : ¬ p false 0 4 := fun t => c17597 h t h8 h7 _x20 h2 _x23 _x36 _x19 _x31
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h12 : ¬ p true 3 6 := fun t => c633 h h10 _x23 _x33 t h11 h1
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h16 : ¬ p true 1 2 := fun t => c117 h h10 h15 _x33 t _x31 h1
  have h17 : ¬ p true 4 6 := fun t => c677 h h10 h15 _x33 h6 h11 t
  have h18 : ¬ p true 3 4 := fun t => c17598 h t h15 _x33 h10 h8 h11 h6 _x23 h3 _x36 h1 _x31
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c782 h t h0 h14 _x20 h19 _x17
  have h21 : ¬ p false 0 2 := fun t => c190 h _x6 t h0 h13 h19 _x20
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1084 h t h21 _x3 h9 h20 h2 _x19 h7)
  have h23 : ¬ p false 2 4 := fun t => c158 h _x6 h22 h13 h19 t h14
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h25 : ¬ p true 0 6 := fun t => c671 h t h15 _x33 h24 h1 h11
  have h26 : ¬ p true 0 1 := fun t => c67 h h15 t _x31 h1 h24 _x33
  exact c1411 h h26 h16 h3 h8 h25 _x36 h12 h17
theorem c17600 (_x33 : p true 2 3) (_x6 : p false 0 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c17571 h t _x17 _x23 _x36 _x19 _x31
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h7 : ¬ p false 5 6 := fun t => c17587 h t _x20 h6 _x17 h5 _x23 h3 _x36 h2 _x31
  have h8 : ¬ p true 1 4 := fun t => c17595 h t _x20 _x17 _x23 _x36 _x19 _x31
  have h9 : ¬ p false 0 4 := fun t => c17597 h t h8 h7 _x20 h1 _x23 _x36 _x19 _x31
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : ¬ p true 3 6 := fun t => c633 h h10 _x23 _x33 t h12 h2
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c17599 h t _x33 _x6 _x20 _x17 _x23 _x36 _x19 _x31)
  have h16 : ¬ p false 3 4 := fun t => c242 h _x6 h15 t h11 h0 h13
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c69 h _x23 t _x31 h2 h17 _x33
  have h19 : ¬ p true 0 6 := fun t => c715 h t h10 h17 _x33 h6 h12
  have h20 : ¬ p true 4 6 := fun t => c625 h h5 _x23 _x33 h17 t h12
  have h21 : ¬ p true 1 2 := fun t => c141 h h5 h10 h17 _x33 t _x31
  exact c1411 h h18 h21 h3 h8 h19 _x36 h14 h20
theorem c17601 (_x6 : p false 0 6) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c17571 h t _x17 _x23 _x36 _x19 _x31
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h7 : ¬ p false 5 6 := fun t => c17587 h t _x20 h6 _x17 h5 _x23 h3 _x36 h2 _x31
  have h8 : ¬ p true 1 4 := fun t => c17595 h t _x20 _x17 _x23 _x36 _x19 _x31
  have h9 : ¬ p false 0 4 := fun t => c17597 h t h8 h7 _x20 h1 _x23 _x36 _x19 _x31
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p true 2 3 := fun t => c17600 h t _x6 _x20 _x17 _x23 _x36 _x19 _x31
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c234 h _x6 t h16 h0 h11 _x20
  have h18 : ¬ p false 1 5 := fun t => c846 h t h11 _x20 h14 h16 _x17
  have h19 : ¬ p false 0 2 := fun t => c202 h _x6 t h16 h13 h11 _x20
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1084 h t h19 h17 h9 h18 h1 _x19 h7)
  have h22 : ¬ p false 3 4 := fun t => c170 h _x6 h21 h11 t h16 h14
  have h23 : ¬ p false 2 4 := fun t => c154 h _x6 h21 h13 h16 t _x20
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h26 : ¬ p true 0 1 := fun t => c61 h h20 t _x31 h6 h25 h24
  have h27 : ¬ p true 1 2 := fun t => c81 h h20 _x23 t _x31 h2 h24
  exact c17583 h h12 h24 h8 h27 h26 h10 h20 h25 h6 _x23 h3 _x36
theorem c17602 (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1069 h t _x3 _x4 _x6 _x10 _x14 _x19 _x21)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c1064 h t _x3 _x4 _x6 _x10 _x14 _x19 _x21)
  have h5 : ¬ p false 3 4 := fun t => c17590 h _x3 _x4 t _x10 _x6 _x21 _x20 _x14 _x8 _x15 _x19
  have h6 : ¬ p false 3 6 := fun t => c176 h h4 h3 _x9 _x20 t _x12
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  exact c655 h h0 _x23 h2 h1 h8 h7
theorem c17603 (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c17602 h t _x10 _x12 _x6 _x4 _x9 _x21 _x20 _x14 _x23 _x8 _x15 _x19)
  have h1 : ¬ p false 0 2 := fun t => c224 h h0 t _x15 _x20 _x9 _x8
  have h2 : ¬ p false 0 1 := fun t => c174 h h0 t _x9 _x20 _x15 _x12
  exact c1074 h h2 h1 _x4 _x6 _x10 _x14 _x19 _x21
theorem c17604 (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c846 h t _x9 _x20 _x15 _x12 _x17
  exact c17603 h h0 _x12 _x19 _x6 _x4 _x9 _x21 _x20 _x14 _x23 _x8 _x15
theorem c17605 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c17571 h t _x17 _x23 _x36 _x19 _x31
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 5 6 := fun t => c17587 h t _x20 h2 _x17 h4 _x23 h5 _x36 h8 _x31
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c17595 h t _x20 _x17 _x23 _x36 _x19 _x31
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c17597 h t h11 h9 _x20 h1 _x23 _x36 _x19 _x31
  have h14 : ¬ p false 0 6 := fun t => c17601 h t _x20 _x17 _x23 _x36 _x19 _x31
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p false 2 3 := fun t => c17604 h t h14 h13 h12 h9 _x20 h1 _x17 _x23 h6 h7 _x19
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c623 h h15 _x23 h17 t h8 h10
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h20 : ¬ p false 1 5 := fun t => c782 h t h0 h7 _x20 h19 _x17
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c17590 h t h13 h19 h20 h14 h9 _x20 h1 h6 h7 _x19)
  have h22 : ¬ p false 0 2 := fun t => c224 h h21 t h7 _x20 h12 h6
  have h23 : ¬ p false 0 1 := fun t => c152 h h21 t h0 h7 _x20 h19
  exact c1074 h h23 h22 h13 h14 h20 h1 _x19 h9
theorem c17606 (_x33 : p true 2 3) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : ¬ p true 1 6 := fun t => c453 h h2 _x23 h1 _x31 t _x41
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 1 2 := fun t => c435 h h6 _x23 t _x31 h5 _x41
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p true 3 6 := fun t => c633 h h2 _x23 _x33 t h0 h5
  have h10 : ¬ p true 3 4 := fun t => c623 h h6 _x23 _x33 t h5 h0
  have h11 : ¬ p true 0 3 := fun t => c675 h h6 t _x33 h1 h5 _x41
  have h12 : ¬ p true 3 5 := fun t => c629 h h2 _x23 _x33 t h0 _x41
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1253 h t h7 _x30 h3 h11 h10 h12 h9)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h17 : ¬ p true 2 4 := fun t => c407 h h6 h15 _x31 h1 t _x41
  have h18 : ¬ p false 0 2 := fun t => c220 h h16 t _x15 h4 h8 h14
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1074 h t h18 _x4 _x6 _x10 _x14 _x19 _x21)
  exact c168 h h16 h20 h8 h19 _x15 h13
theorem c17607 (_x39 : ¬ p true 3 6) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x23 : p true 0 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1252 h _x22 _x28 _x30 _x32 _x33 _x37 t _x39)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1255 h _x22 _x28 _x30 _x32 t _x33 _x37 _x39)
  exact c645 h h1 _x23 _x34 _x41 _x42 h0
theorem c17608 (_x37 : ¬ p true 3 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 2 4 := fun t => c180 h _x3 _x1 h0 _x15 t h1
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c417 h _x23 t _x31 _x42 _x41 h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c17607 h t h4 h3 _x37 _x33 _x42 _x32 _x28 _x30 _x41 _x23)
  have h6 : ¬ p true 0 3 := fun t => c641 h t _x23 h3 _x40 _x42 h5
  have h7 : ¬ p true 3 5 := fun t => c643 h _x26 _x23 h3 _x41 h5 t
  exact c1256 h h4 _x28 _x30 _x32 h6 _x33 _x37 h7
theorem c17609 (_x1 : p false 0 1) (_x3 : p false 0 3) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c453 h _x25 _x23 _x35 _x31 t _x41
  have h1 : ¬ p true 1 2 := fun t => c435 h _x27 _x23 t _x31 _x40 _x41
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c17608 h t _x1 _x3 _x33 _x42 h0 h1 _x30 _x41 _x26 _x23 _x15 _x40 _x31)
  have h4 : ¬ p true 3 6 := fun t => c655 h _x25 _x23 _x35 _x42 t h3
  have h5 : ¬ p true 0 3 := fun t => c657 h t _x23 _x35 _x42 _x41 h3
  have h6 : ¬ p true 3 5 := fun t => c647 h _x27 _x23 _x35 t h3 _x41
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1254 h t h1 _x30 h0 h5 _x33 h6 h4)
  have h9 : ¬ p false 2 4 := fun t => c168 h _x3 _x1 h2 t _x15 h7
  have h10 : ¬ p true 2 4 := fun t => c407 h _x27 h8 _x31 _x35 t _x41
  exact c13 h h9 h10
theorem c17610 (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c17606 h t _x10 _x21 _x4 _x6 _x30 _x41 _x14 _x23 _x15 _x19 _x31
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 1 6 := fun t => c453 h h3 _x23 h2 _x31 t _x41
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 0 1 := fun t => c17609 h t _x3 h0 h1 h3 h6 _x30 _x41 h2 _x26 _x23 _x15 h8 _x31
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c1074 h h9 t _x4 _x6 _x10 _x14 _x19 _x21)
  have h12 : ¬ p true 2 4 := fun t => c407 h h6 h10 _x31 h2 t _x41
  have h13 : ¬ p false 3 4 := fun t => c220 h _x3 h11 _x15 h5 h7 t
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : ¬ p false 3 6 := fun t => c212 h _x3 h11 h14 h7 h5 t
  have h17 : ¬ p true 3 6 := fun t => c655 h h3 _x23 h2 h1 t h15
  exact c18 h h16 h17
theorem c17611 (_x10 : ¬ p false 1 5) (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 3 := fun t => c17610 h t _x10 _x21 _x4 _x6 _x30 _x41 _x14 _x26 _x23 _x15 _x19 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1069 h t h4 _x4 _x6 _x10 _x14 _x19 _x21)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c1064 h t h4 _x4 _x6 _x10 _x14 _x19 _x21)
  have h8 : ¬ p true 3 6 := fun t => c653 h h5 _x23 h2 h3 _x41 t
  have h9 : ¬ p true 3 4 := fun t => c657 h h5 _x23 h2 h0 _x41 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  exact c172 h h7 h6 h1 h11 h10 _x15
theorem c17612 (_x39 : ¬ p true 3 6) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x40 : p true 4 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c17607 h _x39 _x22 _x34 _x37 t _x42 _x32 _x28 _x30 _x41 _x23)
  have h1 : ¬ p true 0 3 := fun t => c675 h _x27 t h0 _x35 _x40 _x41
  have h2 : ¬ p true 3 5 := fun t => c629 h _x25 _x23 h0 t _x42 _x41
  exact c1253 h _x22 _x28 _x30 _x32 h1 _x37 h2 _x39
theorem c17613 (_x37 : ¬ p true 3 4) (_x10 : p false 1 5) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c453 h _x25 _x23 _x35 _x31 t _x41
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 1 2 := fun t => c435 h _x27 _x23 t _x31 _x40 _x41
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 4 := fun t => c856 h h1 _x10 _x17 h3 t _x15
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c417 h _x23 t _x31 _x42 _x41 h5
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c17612 h t h6 h5 _x37 _x42 h0 _x25 h2 _x27 _x30 _x41 _x35 _x23 _x40)
  have h8 : ¬ p true 0 3 := fun t => c641 h t _x23 h5 _x40 _x42 h7
  have h9 : ¬ p true 2 3 := fun t => c709 h _x26 _x25 h5 t h7 _x42
  have h10 : ¬ p true 3 5 := fun t => c643 h _x26 _x23 h5 _x41 h7 t
  exact c1256 h h6 h2 _x30 h0 h8 h9 _x37 h10
theorem c17614 (_x21 : ¬ p false 5 6) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 1 6 := fun t => c453 h h1 _x23 h0 _x31 t _x41
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 1 2 := fun t => c435 h h4 _x23 t _x31 h3 _x41
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c17611 h t _x21 _x4 _x6 _x30 _x41 _x14 _x26 _x23 _x15 _x19 _x31)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c17613 h t h8 h7 h1 h4 _x30 _x41 h0 _x17 _x26 _x23 _x15 h3 _x31)
  have h10 : ¬ p true 2 3 := fun t => c715 h h4 h1 h9 t h0 h7
  have h11 : ¬ p true 3 6 := fun t => c655 h h1 _x23 h0 h7 t h9
  have h12 : ¬ p true 0 3 := fun t => c657 h t _x23 h0 h7 _x41 h9
  have h13 : ¬ p true 3 5 := fun t => c647 h h4 _x23 h0 t h9 _x41
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1254 h t h5 _x30 h2 h12 h10 h13 h11)
  have h16 : ¬ p false 2 4 := fun t => c832 h h8 h6 t _x15 h14 _x17
  have h17 : ¬ p true 2 4 := fun t => c407 h h4 h15 _x31 h0 t _x41
  exact c13 h h16 h17
theorem c17615 (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 2 4 := fun t => c816 h _x9 h4 _x17 _x21 h5 t
  have h7 : ¬ p false 3 4 := fun t => c786 h _x9 h0 h5 _x21 _x17 t
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : ¬ p true 0 1 := fun t => c407 h h1 t _x31 _x35 h8 h2
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c272 h t h10 h0 h5 _x21 _x17
  have h12 : ¬ p false 0 2 := fun t => c280 h t h10 h4 _x17 _x21 h5
  exact c1012 h h12 h11 _x5 _x6 h6 h7 _x19 _x20
theorem c17616 (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c731 h _x27 _x26 _x35 t _x37 _x41
  have h1 : ¬ p true 3 6 := fun t => c651 h _x27 _x23 _x35 _x40 _x37 t
  have h2 : ¬ p true 3 5 := fun t => c647 h _x27 _x23 _x35 t _x37 _x41
  have h3 : ¬ p true 0 3 := fun t => c657 h t _x23 _x35 _x42 _x41 _x37
  exact c1254 h _x22 _x28 _x30 _x32 h3 h0 h2 h1
theorem c17617 (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x27 : p true 0 6) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p true 3 4 := fun t => c17616 h t _x32 _x22 _x42 _x28 _x27 _x30 _x41 _x35 _x26 _x23 _x40
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 h0 _x15 t h3
  have h5 : ¬ p false 2 3 := fun t => c178 h _x4 _x1 h1 _x15 t h3
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  exact c631 h _x26 _x23 h7 h6 _x41 _x40
theorem c17618 (_x32 : p true 1 6) (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h2 : ¬ p true 2 4 := fun t => c449 h _x26 _x23 t _x41 _x32 _x31
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c162 h _x4 h1 _x8 t _x15 h3
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c631 h _x26 _x23 t h5 _x41 _x40
  have h7 : ¬ p true 0 3 := fun t => c333 h t _x23 _x35 _x31 _x32 h5
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  exact c13312 h _x9 h0 h9 _x6 _x4 h8 h1 h3
theorem c17619 (_x6 : ¬ p false 0 6) (_x30 : ¬ p true 1 4) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 4 6 := fun t => c17605 h t _x17 _x23 _x36 _x19 _x31
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c17571 h t _x17 _x23 _x36 _x19 _x31
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p true 1 2 := fun t => c435 h h11 _x23 t _x31 h10 h2
  have h13 : ¬ p false 5 6 := fun t => c17615 h t _x6 h0 h1 h4 _x17 h5 _x36 _x19 _x31
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c17614 h h13 t _x6 _x30 h2 h3 _x17 h6 _x23 h9 _x19 _x31)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c17144 h h15 h8 t)
  have h17 : ¬ p true 1 6 := fun t => c17618 h t h15 _x6 h0 h2 h4 h6 _x23 h8 h9 h10 _x31
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c17617 h h17 t h16 h15 h14 h12 h11 _x30 h2 h4 h6 _x23 h9 h10)
  have h20 : ¬ p true 2 4 := fun t => c407 h h11 h19 _x31 h4 t h2
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c162 h h15 h16 h8 t h9 h21
  have h23 : ¬ p false 0 3 := fun t => c232 h h15 t h8 h18 h9 h21
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  exact c533 h h25 h19 _x31 h10 h2 h24
theorem c17621 (_x13 : p false 2 4) (_x1 : p false 0 1) (_x42 : p true 5 6) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c230 h _x6 t _x8 _x9 _x13 _x15
  have h1 : ¬ p false 3 4 := fun t => c158 h _x6 _x1 _x8 t _x13 _x15
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c657 h h2 _x23 _x35 _x42 _x41 h3
theorem c17623 (_x16 : p false 3 4) (_x1 : p false 0 1) (_x42 : p true 5 6) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c258 h _x6 t _x16 _x8 h0 _x15
  have h2 : ¬ p false 0 3 := fun t => c242 h _x6 t _x16 _x9 h0 _x15
  have h3 : ¬ p false 2 3 := fun t => c170 h _x6 _x1 _x9 _x16 t _x15
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  exact c677 h h4 h5 h6 _x35 _x42 _x41
theorem c17624 (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p false 2 4 := fun t => c17621 h t _x1 h0 _x6 _x9 h1 h2 _x23 _x8 _x15
  have h5 : ¬ p false 3 4 := fun t => c17623 h t _x1 h0 _x6 _x9 h1 h2 _x8 _x15
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c625 h h3 _x23 t h6 h1 h0
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c252 h _x6 t _x9 _x8 h8 _x15
  have h10 : ¬ p false 1 5 := fun t => c290 h _x6 _x1 t _x17 h8 _x15
  exact c1770 h h9 h4 h5 _x20 _x5 h10 _x14 _x21
theorem c17625 (_x21 : ¬ p false 5 6) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p false 0 1 := fun t => c17624 h t _x21 _x6 _x9 _x20 _x14 _x17 _x5 _x23 _x8 _x15
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h h3 t)
  have h5 : ¬ p false 0 4 := fun t => c17144 h t _x8 h3
  have h6 : ¬ p true 2 4 := fun t => c417 h _x23 h4 _x31 h2 h0 t
  have h7 : ¬ p true 1 6 := fun t => c425 h _x23 h4 t h0 _x40 h1
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : ¬ p false 0 3 := fun t => c230 h _x6 t _x8 _x9 h8 _x15
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c653 h h11 _x23 h1 _x40 h0 t
  have h13 : ¬ p true 3 4 := fun t => c657 h h11 _x23 h1 h2 h0 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : ¬ p false 1 5 := fun t => c832 h t _x9 h8 _x15 h14 _x17
  exact c13862 h h5 _x14 h10 h3 h8 _x21 h16 h9 _x15 h15 _x8
theorem c17626 (_x30 : ¬ p true 1 4) (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c17605 h t _x17 _x23 _x36 _x19 _x31
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 2 5 := fun t => c17571 h t _x17 _x23 _x36 _x19 _x31
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c17619 h t _x30 _x17 _x23 _x36 _x19 _x31)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c17625 h t h12 h11 h1 h3 _x17 h5 _x23 h8 h9 h10 _x31)
  have h14 : ¬ p false 2 4 := fun t => c816 h h11 h8 _x17 h13 h9 t
  have h15 : ¬ p false 3 4 := fun t => c786 h h11 h0 h9 h13 _x17 t
  have h16 : ¬ p false 0 4 := fun t => c586 h h12 t h11 h8 _x17 h13
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : ¬ p true 1 6 := fun t => c449 h h6 _x23 h17 h2 t _x31
  have h21 : ¬ p false 0 1 := fun t => c17585 h h12 h19 t h17 h13 h4 _x17 h6 _x23 h7 _x36 h10 _x31
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h21 t)
  have h23 : ¬ p true 0 6 := fun t => c407 h t h22 _x31 h4 h17 h2
  have h24 : ¬ p true 5 6 := fun t => c417 h _x23 h22 _x31 t h2 h17
  have h25 : ¬ p true 0 3 := fun t => c61 h t h22 _x31 h4 h17 h18
  have h26 : ¬ p true 3 5 := fun t => c65 h _x23 h22 _x31 t h18 h17
  have h27 : ¬ p true 2 3 := fun t => c69 h _x23 h22 _x31 h10 h18 t
  exact c1755 h h25 h7 h27 h26 h23 h20 _x36 h24
theorem c17628 (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c87 h _x26 _x23 t _x37 _x30 _x31
  have h1 : ¬ p true 0 3 := fun t => c101 h t _x23 _x35 _x31 _x30 _x37
  have h2 : ¬ p true 3 5 := fun t => c53 h _x23 _x22 _x30 _x37 t _x35
  exact c1755 h h1 _x29 h0 h2 _x27 _x32 _x36 _x42
theorem c17629 (_x22 : p true 0 1) (_x21 : p false 5 6) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c451 h t _x23 _x35 _x31 _x30 _x41
  have h2 : ¬ p true 5 6 := fun t => c405 h _x23 _x22 _x30 _x41 t _x35
  have h3 : ¬ p true 1 6 := fun t => c425 h _x23 _x22 t _x41 _x40 _x35
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p true 3 4 := fun t => c17628 h t h3 h2 _x22 h1 _x30 _x35 _x26 _x23 _x29 _x36 _x31
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c754 h h4 h0 t h6 _x17 _x21
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c17579 h h1 h2 t h5 h3 _x30 _x22 h8 _x23 _x29 _x36 _x40 _x31)
  have h10 : ¬ p true 3 5 := fun t => c57 h _x23 _x22 _x30 _x40 t h9
  have h11 : ¬ p true 0 3 := fun t => c67 h t _x22 _x31 _x40 h8 h9
  exact c17581 h h2 h11 h10 h5 h3 _x22 h8 _x35 _x29 _x36 _x31
theorem c17630 (_x21 : p false 5 6) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c451 h t _x23 _x35 _x31 _x30 _x41
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p true 0 1 := fun t => c17629 h t _x21 _x30 _x41 _x35 _x17 _x26 _x23 _x29 _x36 _x40 _x31
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c272 h t h6 h0 h4 _x21 _x17
  have h8 : ¬ p false 2 3 := fun t => c262 h h2 h6 h0 t _x17 _x21
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : ¬ p true 3 4 := fun t => c101 h h9 _x23 _x35 _x31 _x30 t
  have h12 : ¬ p true 0 4 := fun t => c121 h t h9 h10 _x35 _x31 _x30
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  exact c258 h h2 h14 h13 h3 h0 h4
theorem c17631 (_x16 : p false 3 4) (_x1 : p false 0 1) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 4 := fun t => c258 h _x6 t _x16 _x8 h0 _x15
  have h5 : ¬ p false 2 4 := fun t => c158 h _x6 _x1 _x8 _x16 t _x15
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c1780 h h4 _x9 h5 _x20 _x5 t _x14 _x21)
  have h8 : ¬ p false 0 3 := fun t => c362 h _x6 t _x17 h7 h0 _x15
  have h9 : ¬ p false 2 3 := fun t => c290 h _x6 _x1 h7 _x17 t _x15
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  exact c677 h h6 h10 h11 h3 h1 h2
theorem c17632 (_x17 : p false 3 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p false 2 5 := fun t => c17571 h t _x17 _x23 _x36 _x19 _x31
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c17605 h t _x17 _x23 _x36 _x19 _x31
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c17626 h t _x17 _x23 _x36 _x19 _x31)
  have h11 : ¬ p true 0 6 := fun t => c451 h t _x23 h7 _x31 h10 h9
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c17630 h t h10 h9 h7 _x17 h1 _x23 h2 _x36 h5 _x31
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p false 1 4 := fun t => c17625 h h13 h12 t h8 h6 _x17 h0 _x23 h3 h4 h5 _x31
  have h16 : ¬ p true 0 1 := fun t => c405 h _x23 t h10 h9 h14 h7
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c17631 h t h17 h15 h13 h12 h8 h6 _x17 h0 h3 h4
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c87 h h1 _x23 t h19 h10 _x31
  have h21 : ¬ p true 0 3 := fun t => c101 h t _x23 h7 _x31 h10 h19
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : ¬ p false 1 5 := fun t => c290 h h12 h17 t _x17 h22 h4
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c1775 h t h15 h18 h8 h0 h23 h6 h13)
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c1765 h h15 t h18 h8 h0 h23 h6 h13)
  have h26 : ¬ p false 3 6 := fun t => c162 h h24 h17 h3 t h4 h25
  have h27 : ¬ p false 1 6 := fun t => c256 h h12 h24 h25 h22 h3 t
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c18 h h26 t)
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  exact c13342 h h21 h1 h5 h7 h10 _x31 h28 h29 h19
theorem c17633 (_x4 : p false 0 4) (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c252 h _x6 _x4 t _x8 _x12 _x15
  have h1 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 _x8 _x18 _x15 t
  exact c1763 h h0 h1 _x16 _x20 _x5 _x14 _x17 _x21
theorem c17634 (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c17633 h t _x20 _x18 _x21 _x12 _x16 _x1 _x6 _x14 _x17 _x5 _x8 _x15
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1768 h h0 t _x16 _x20 _x5 _x14 _x17 _x21)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c1773 h h0 t _x16 _x20 _x5 _x14 _x17 _x21)
  exact c230 h _x6 _x3 _x8 h2 h1 _x15
theorem c17635 (_x18 : p false 3 6) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c17634 h t _x18 _x21 _x3 _x12 _x16 _x1 _x6 _x14 _x17 _x5 _x8 _x15)
  have h2 : ¬ p false 0 4 := fun t => c156 h t _x1 _x8 _x12 _x15 h1
  have h3 : ¬ p false 2 4 := fun t => c148 h _x3 _x1 h0 t h1 _x18
  have h4 : ¬ p false 1 4 := fun t => c174 h _x3 _x1 t h1 _x15 _x12
  exact c1783 h h2 h4 h3 _x16 _x5 _x14 _x17 _x21
theorem c17636 (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p true 3 6 := fun t => c2332 h h0 h1 h2 _x41 _x40 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  exact c17635 h h4 _x21 _x15 _x3 _x12 _x16 _x1 _x6 _x14 _x17 _x5 _x8
theorem c17637 (_x20 : p false 4 6) (_x21 : p false 5 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c294 h _x3 _x1 t _x21 _x15 _x12
  have h1 : ¬ p false 0 4 := fun t => c156 h t _x1 _x8 _x12 _x15 _x20
  have h2 : ¬ p false 1 4 := fun t => c174 h _x3 _x1 t _x20 _x15 _x12
  exact c15407 h _x12 _x17 _x21 h2 h1 h0 _x16 _x14 _x1 _x15 _x20 _x6 _x8
theorem c17638 (_x4 : ¬ p false 0 4) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c1771 h _x4 t _x16 _x20 _x5 _x10 _x14 _x17)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1776 h _x4 t _x16 _x20 _x5 _x10 _x14 _x17)
  exact c230 h _x6 _x3 _x8 h1 h0 _x15
theorem c17639 (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 6 := fun t => c451 h t _x23 _x35 _x31 _x30 _x41
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h0)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 2 3 := fun t => c87 h h2 _x23 t h3 _x30 _x31
  have h5 : ¬ p true 0 3 := fun t => c101 h t _x23 _x35 _x31 _x30 h3
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c17636 h t h7 h6 _x16 _x1 h1 _x41 _x14 _x17 _x5 _x8 _x15 _x40)
  have h9 : ¬ p false 1 5 := fun t => c294 h h7 _x1 t h8 _x15 h6
  have h10 : ¬ p false 4 6 := fun t => c17637 h t h8 h7 h6 _x16 _x1 h1 _x14 _x17 _x8 _x15
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c17638 h t h10 h9 h7 _x16 h1 _x14 _x17 _x5 _x8 _x15)
  have h12 : ¬ p false 1 4 := fun t => c252 h h1 h11 t _x8 h6 _x15
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c1766 h h12 t _x16 h10 _x5 h9 _x14 _x17)
  have h14 : ¬ p false 1 6 := fun t => c256 h h1 h11 h13 h6 _x8 t
  have h15 : ¬ p false 3 6 := fun t => c162 h h11 _x1 _x8 t _x15 h13
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  exact c13342 h h5 h2 _x40 _x35 _x30 _x31 h17 h16 h3
theorem c17640 (_x1 : p false 0 1) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c451 h t _x23 _x35 _x31 _x30 _x41
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c17639 h t _x1 _x41 _x14 _x30 _x35 _x17 _x5 _x23 _x8 _x15 _x40 _x31)
  have h5 : ¬ p false 0 4 := fun t => c258 h h2 t h4 _x8 h0 _x15
  have h6 : ¬ p false 2 4 := fun t => c158 h h2 _x1 _x8 h4 t _x15
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : ¬ p true 2 3 := fun t => c89 h h7 _x23 t h3 _x31 _x30
  have h10 : ¬ p true 0 3 := fun t => c93 h t _x23 h8 _x30 _x31 h3
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : ¬ p false 1 4 := fun t => c170 h h2 _x1 t h4 h11 _x15
  have h14 : ¬ p false 4 6 := fun t => c142 h h2 _x1 h0 h11 h4 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1778 h h5 h13 h6 h14 _x5 _x14 _x17 t)
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c1781 h h5 h13 h6 h14 _x5 t _x14 _x17)
  exact c294 h h12 _x1 h16 h15 _x15 h11
theorem c17641 (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p true 0 6 := fun t => c451 h t _x23 _x35 _x31 _x30 _x41
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c17640 h t _x41 _x14 _x30 _x35 h1 h3 _x23 h6 h7 h8 _x31
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c17144 h t h6 h11
  have h14 : ¬ p true 5 6 := fun t => c405 h _x23 h12 _x30 _x41 t _x35
  have h15 : ¬ p true 1 6 := fun t => c425 h _x23 h12 t _x41 h8 _x35
  have h16 : ¬ p true 2 3 := fun t => c57 h _x23 h12 _x30 h8 h2 t
  have h17 : ¬ p true 3 4 := fun t => c53 h _x23 h12 _x30 t h2 _x35
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h20 : ¬ p true 2 4 := fun t => c17580 h h16 h15 _x30 h12 t _x35 h4 _x23 h5 _x36 h8 _x31
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h23 : ¬ p false 1 5 := fun t => c804 h t h6 h21 h22 h7 h18
  have h24 : ¬ p false 0 2 := fun t => c214 h h10 t h22 h21 h6 h19
  have h25 : ¬ p false 0 3 := fun t => c244 h h10 t h21 h22 h0 h19
  exact c1086 h h11 h24 h25 h13 h23 _x14 h1 _x19
theorem c17642 (_x6 : p false 0 6) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c17641 h t _x14 _x30 _x35 _x23 _x36 _x19 _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 0 4 := fun t => c258 h _x6 t _x16 h8 h0 h9
  have h12 : ¬ p false 0 2 := fun t => c190 h _x6 t h0 h8 _x16 h2
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : ¬ p true 2 3 := fun t => c89 h h13 _x23 t h4 _x31 _x30
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 1 := fun t => c142 h _x6 t h0 h15 _x16 h2
  have h17 : ¬ p false 1 5 := fun t => c744 h t h0 h15 _x16 h2 _x21
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c2466 h h11 _x19 h17 _x14 t h12 h2 h3 h15 h0 _x16)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h20 : ¬ p false 2 4 := fun t => c226 h _x6 h18 h8 h0 t h2
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c17580 h h14 t _x30 h19 h21 _x35 h6 _x23 h7 _x36 h10 _x31)
  exact c17574 h _x30 h22 h16 h21 _x35 h6 _x23 h7 _x36 h10 _x31
theorem c17643 (_x1 : ¬ p false 0 1) (_x11 : p false 1 6) (_x6 : ¬ p false 0 6) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h5 : ¬ p true 2 3 := fun t => c57 h _x23 h3 _x30 h2 h1 t
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c744 h t h0 h6 _x16 _x20 _x21
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c1071 h _x1 t h4 _x6 h7 _x14 _x17 _x19)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c1076 h _x1 t h4 _x6 h7 _x14 _x17 _x19)
  exact c200 h h8 h9 h0 _x11 _x20 _x16
theorem c17644 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c17641 h t _x14 _x30 _x35 _x23 _x36 _x19 _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : ¬ p false 0 6 := fun t => c17642 h t _x21 _x16 _x14 _x30 _x35 _x23 _x36 _x19 _x31
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c455 h h10 _x23 _x35 h8 _x30 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c17643 h t h12 h9 _x21 _x16 h2 _x14 _x30 h3 _x23 h6 _x19)
  have h14 : ¬ p false 0 3 := fun t => c152 h t h13 h0 h7 h2 _x16
  have h15 : ¬ p false 0 2 := fun t => c160 h t h13 h6 _x16 h2 h7
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : ¬ p true 3 4 := fun t => c101 h h16 _x23 _x35 _x31 _x30 t
  have h18 : ¬ p true 2 4 := fun t => c93 h h16 _x23 t _x30 _x31 h4
  have h19 : ¬ p true 1 2 := fun t => c77 h h16 _x23 t _x30 h8 h4
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h21 : ¬ p false 1 5 := fun t => c804 h t h6 _x16 h20 h7 _x21
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c1066 h h15 h14 t h9 h21 _x14 h3 _x19)
  have h23 : ¬ p false 2 3 := fun t => c17592 h h22 t h2 h6 h7
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  have h25 : ¬ p true 0 1 := fun t => c57 h _x23 t _x30 h8 h4 h24
  have h26 : ¬ p true 0 4 := fun t => c121 h t h16 h24 _x35 _x31 _x30
  exact c1305 h h25 h19 h5 h11 h26 h18 h17 h1
theorem c17645 (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p false 0 3 := fun t => c152 h t _x1 h0 h6 _x20 _x16
  have h9 : ¬ p false 0 2 := fun t => c160 h t _x1 h5 _x16 _x20 h6
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c1062 h h9 h8 t _x6 _x14 h3 _x19 _x21)
  have h12 : ¬ p false 2 3 := fun t => c17592 h h11 t _x20 h5 h6
  have h13 : ¬ p true 2 3 := fun t => c17596 h h1 t h10 h11 h2 _x35 _x23 h4 h6 h7 _x31
  exact c12 h h12 h13
theorem c17646 (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c17644 h t _x16 _x14 _x30 _x35 _x23 _x36 _x19 _x31
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 4 6 := fun t => c17641 h t _x14 _x30 _x35 _x23 _x36 _x19 _x31
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 2 4 := fun t => c443 h h8 _x23 t _x30 _x31 h1
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c17645 h t _x6 h0 _x16 h3 _x14 _x35 _x23 _x36 _x19 _x31
  have h12 : ¬ p false 0 4 := fun t => c17144 h t h6 h11
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c1067 h h11 t h12 _x6 _x14 h4 _x19 h0)
  exact c17498 h h3 h11 _x14 h0 h13 h4 h10 h12 _x23 h6 h7 _x19
theorem c17647 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c17641 h t _x14 _x30 _x35 _x23 _x36 _x19 _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 5 6 := fun t => c17644 h t _x16 _x14 _x30 _x35 _x23 _x36 _x19 _x31
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c17646 h t _x16 _x14 _x30 _x35 _x23 _x36 _x19 _x31)
  have h14 : ¬ p false 0 4 := fun t => c258 h h13 t _x16 h8 h0 h9
  have h15 : ¬ p false 0 2 := fun t => c190 h h13 t h0 h8 _x16 h2
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h17 : ¬ p true 2 3 := fun t => c89 h h16 _x23 t h4 _x31 _x30
  have h18 : ¬ p true 1 6 := fun t => c457 h h16 _x23 _x35 h12 t _x30
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : ¬ p false 0 1 := fun t => c142 h h13 t h0 h19 _x16 h2
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h20 t)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c1082 h h20 h15 t h14 _x14 h3 _x19 h11)
  have h23 : ¬ p true 2 4 := fun t => c17580 h h17 h18 _x30 h21 t _x35 h6 _x23 h7 _x36 h10 _x31
  have h24 : ¬ p false 2 4 := fun t => c226 h h13 h22 h8 h0 t h2
  exact c13 h h24 h23
theorem c17648 (_x21 : ¬ p false 5 6) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 h2 h1 _x35
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c1783 h _x4 _x9 t _x16 _x5 _x14 _x17 _x21)
  have h7 : ¬ p true 1 6 := fun t => c457 h h0 _x23 _x35 h5 t _x30
  have h8 : ¬ p false 1 6 := fun t => c186 h _x3 h4 t _x20 h6 _x12
  exact c11 h h8 h7
theorem c17649 (_x14 : ¬ p false 2 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 4 6 := fun t => c17641 h t _x14 _x30 _x35 _x23 _x36 _x19 _x31
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c17647 h t _x14 _x30 _x35 _x23 _x36 _x19 _x31
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c87 h h3 _x23 t h11 _x30 _x31
  have h13 : ¬ p true 0 3 := fun t => c101 h t _x23 _x35 _x31 _x30 h11
  have h14 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 h11 h1 _x35
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h18 : ¬ p false 0 4 := fun t => c156 h t h17 h5 h15 h6 h9
  have h19 : ¬ p false 1 4 := fun t => c174 h h16 h17 t h9 h6 h15
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c17648 h t h19 h18 h16 h15 h10 h9 _x14 _x30 _x35 h0 h2 _x23)
  have h21 : ¬ p false 0 6 := fun t => c17637 h h9 h20 h16 h15 h10 h17 t _x14 h0 h5 h6
  have h22 : ¬ p false 1 5 := fun t => c294 h h16 h17 t h20 h6 h15
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c6 h h21 t)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c1786 h h18 h19 t h10 h2 h22 _x14 h0)
  have h25 : ¬ p true 1 6 := fun t => c455 h h23 _x23 _x35 h7 _x30 t
  have h26 : ¬ p false 1 6 := fun t => c186 h h16 h17 t h9 h24 h15
  exact c11 h h26 h25
theorem c17650 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x26 : p true 0 5) (_x8 : p false 1 3) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 h0 _x14 _x21 t
  have h2 : ¬ p false 0 6 := fun t => c274 h t _x1 _x8 _x12 _x14 _x21
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  exact c613 h h4 _x26 _x31 _x30 _x37 h3
theorem c17651 (_x27 : p true 0 6) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 6 := fun t => c455 h _x27 _x23 _x35 _x40 _x30 t
  have h1 : ¬ p true 4 6 := fun t => c451 h _x27 _x23 _x35 _x31 _x30 t
  have h2 : ¬ p true 2 4 := fun t => c443 h _x27 _x23 t _x30 _x31 _x42
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  exact c186 h _x3 _x1 h3 h4 h5 _x12
theorem c17652 (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c156 h t _x1 _x8 _x12 _x15 _x20
  have h1 : ¬ p false 1 4 := fun t => c174 h _x3 _x1 t _x20 _x15 _x12
  have h2 : ¬ p false 2 4 := fun t => c154 h _x6 _x1 _x8 _x12 t _x20
  exact c1784 h h0 h1 h2 _x16 _x5 _x10 _x17 _x21
theorem c17653 (_x13 : ¬ p false 2 4) (_x20 : ¬ p false 4 6) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c1769 h t _x13 _x16 _x20 _x5 _x10 _x17 _x21)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1764 h t _x13 _x16 _x20 _x5 _x10 _x17 _x21)
  exact c252 h _x6 h0 h1 _x8 _x12 _x15
theorem c17654 (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 2 3 := fun t => c87 h h1 _x23 t h2 _x30 _x31
  have h4 : ¬ p true 0 3 := fun t => c101 h t _x23 _x35 _x31 _x30 h2
  have h5 : ¬ p true 0 1 := fun t => c53 h _x23 t _x30 h2 h0 _x35
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h9 : ¬ p false 5 6 := fun t => c17650 h t h8 h7 h6 h2 _x14 _x30 h1 _x8 _x31
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 0 6 := fun t => c17651 h t h10 h8 h7 h6 _x30 _x35 _x23 _x40 _x31
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c350 h h12 h7 _x8 t _x14 _x15
  have h14 : ¬ p false 4 6 := fun t => c17652 h t h13 h12 h9 h8 h7 h6 _x16 _x17 _x5 _x8 _x15
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c2332 h h2 h0 h10 h15 _x40 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c17653 h t h14 h13 h12 h9 h6 _x16 _x17 _x5 _x8 _x15)
  have h19 : ¬ p false 1 4 := fun t => c17621 h h18 h8 h10 h12 t h15 _x35 _x23 _x8 _x15
  have h20 : ¬ p false 0 4 := fun t => c162 h t h8 _x8 h17 _x15 h18
  exact c1774 h h20 h19 _x16 h14 _x5 h13 _x17 h9
theorem c17655 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c152 h _x3 _x1 h0 _x15 t _x16
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c451 h t _x23 _x35 _x31 _x30 h2
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : ¬ p false 0 4 := fun t => c258 h h4 t _x16 _x8 h0 _x15
  have h6 : ¬ p false 2 4 := fun t => c158 h h4 _x1 _x8 _x16 t _x15
  have h7 : ¬ p false 1 5 := fun t => c350 h h4 _x3 _x8 t _x14 _x15
  have h8 : ¬ p false 1 4 := fun t => c242 h h4 _x3 _x16 t h0 _x15
  exact c1779 h h5 h8 h6 h1 _x5 h7 _x17 _x21
theorem c17656 (_x1 : p false 0 1) (_x21 : ¬ p false 5 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c17649 h t _x30 _x35 _x23 _x36 _x19 _x31)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c17654 h t h7 _x30 _x35 h6 h5 _x23 h4 h2 h1 _x31)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h10 : ¬ p false 0 3 := fun t => c17655 h t _x1 _x21 h8 h7 _x30 _x35 h6 h5 _x23 h4 h2 _x31
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c93 h h11 _x23 t _x30 _x31 h9
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c158 h t _x1 h4 h8 h13 h2
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c451 h h15 _x23 _x35 _x31 _x30 t
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c808 h t h4 h8 h17 h2 h7
  have h19 : ¬ p false 0 2 := fun t => c160 h t _x1 h4 h8 h17 h2
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c1063 h h19 h10 t h14 h18 h6 _x19 _x21)
  have h21 : ¬ p false 2 3 := fun t => c17592 h h20 t h17 h4 h2
  have h22 : ¬ p true 2 3 := fun t => c17596 h h15 t h11 h20 h0 _x35 _x23 h3 h2 h1 _x31
  exact c12 h h21 h22
theorem c17657 (_x3 : ¬ p false 0 3) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c1083 h _x1 t _x3 h1 _x10 _x17 _x19 _x21)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c1068 h _x1 _x3 h1 t _x10 _x17 _x19 _x21)
  exact c190 h h3 h2 h0 _x8 _x16 _x20
theorem c17658 (_x21 : ¬ p false 5 6) (_x30 : p true 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h6 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c17649 h t _x30 _x35 _x23 _x36 _x19 _x31)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c17654 h t h7 _x30 _x35 h6 h5 _x23 h4 h2 h1 _x31)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : ¬ p false 0 1 := fun t => c17656 h t _x21 _x30 _x35 _x23 _x36 _x19 _x31
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h11)
  have h14 : ¬ p false 0 4 := fun t => c17144 h t h4 h11
  have h15 : ¬ p true 4 6 := fun t => c405 h _x23 h12 _x30 t h10 _x35
  have h16 : ¬ p true 2 3 := fun t => c57 h _x23 h12 _x30 h1 h9 t
  have h17 : ¬ p true 3 4 := fun t => c53 h _x23 h12 _x30 t h9 _x35
  have h18 : ¬ p true 1 6 := fun t => c457 h h13 _x23 _x35 h10 t _x30
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h20 : ¬ p true 2 4 := fun t => c17578 h h10 h16 h17 h18 _x30 h12 t _x35 _x23 h3 _x36 _x31
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : ¬ p false 1 5 := fun t => c808 h t h4 h8 h19 h2 h7
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c17657 h t h22 h19 h11 _x21 h8 h6 h4 _x19)
  have h25 : ¬ p false 0 6 := fun t => c244 h t h24 h8 h23 h0 h21
  have h26 : ¬ p false 0 2 := fun t => c216 h h24 t h23 h19 h21 h4
  exact c1073 h h11 h26 h14 h25 h22 h6 _x19 _x21
theorem c17659 (_x30 : p true 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c17649 h t _x30 _x35 _x23 _x36 _x19 _x31)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c17654 h t h8 _x30 _x35 h1 h3 _x23 h5 h6 h7 _x31)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c17658 h t _x30 _x35 _x23 _x36 _x19 _x31)
  have h11 : ¬ p false 4 6 := fun t => c776 h h5 h0 h8 h10 t h9
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 6 := fun t => c451 h t _x23 _x35 _x31 _x30 h12
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c346 h h14 t h5 h0 h8 h10
  have h16 : ¬ p false 0 4 := fun t => c258 h h14 t h9 h5 h0 h6
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h19 : ¬ p true 2 4 := fun t => c93 h h17 _x23 t _x30 _x31 h2
  have h20 : ¬ p true 1 6 := fun t => c453 h h18 _x23 _x35 _x31 t h12
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  exact c802 h h22 h5 h9 h21 h8 h10
theorem c17660 (_x14 : p false 2 5) (_x39 : ¬ p true 3 6) (_x6 : p false 0 6) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 4 := fun t => c466 h _x6 t _x9 h0 _x14 _x21
  have h4 : ¬ p false 2 4 := fun t => c824 h _x9 h2 h1 _x21 _x14 t
  have h5 : ¬ p false 3 4 := fun t => c774 h _x9 h0 _x14 _x21 h1 t
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h9 : ¬ p true 1 2 := fun t => c127 h h6 _x24 _x38 _x31 t h7
  exact c17486 h _x24 h9 h8 _x35 _x38 _x39 h7 _x23 _x29 _x36 _x31
theorem c17661 (_x37 : p true 3 4) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p true 3 6 := fun t => c653 h h6 _x23 _x35 h7 _x41 t
  have h9 : ¬ p false 2 5 := fun t => c17660 h t h8 _x6 h6 _x21 h5 _x35 h3 _x23 h1 _x36 _x31
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h12 : ¬ p true 5 6 := fun t => c657 h h6 _x23 _x35 t _x41 _x37
  have h13 : ¬ p true 1 2 := fun t => c81 h h6 _x23 t _x31 h7 _x37
  have h14 : ¬ p true 0 6 := fun t => c647 h t _x23 _x35 h3 _x37 _x41
  have h15 : ¬ p true 2 4 := fun t => c17486 h h6 h13 _x37 _x35 h3 h8 t _x23 h1 _x36 _x31
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1410 h t h13 h1 h4 h14 _x36 h8 h12)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : ¬ p true 2 3 := fun t => c69 h _x23 h16 _x31 h7 _x37 t
  have h19 : ¬ p false 0 2 := fun t => c210 h _x6 t h17 h5 h11 h10
  have h20 : ¬ p false 0 4 := fun t => c254 h _x6 t h17 h0 h11 h10
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h22 : ¬ p false 0 1 := fun t => c166 h _x6 t h5 h17 h21 h10
  have h23 : ¬ p false 1 5 := fun t => c828 h t h5 h17 h21 h10 _x21
  exact c1086 h h22 h19 _x3 h20 h23 h9 h2 _x19
theorem c17662 (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 4 := fun t => c258 h _x6 t _x16 _x8 h0 _x15
  have h2 : ¬ p false 1 5 := fun t => c804 h t _x8 _x16 _x13 _x15 _x21
  have h3 : ¬ p false 0 1 := fun t => c158 h _x6 t _x8 _x16 _x13 _x15
  exact c1086 h h3 _x2 _x3 h1 h2 _x14 _x17 _x19
theorem c17663 (_x41 : p true 4 6) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : ¬ p true 3 6 := fun t => c653 h h1 _x23 _x35 h9 _x41 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c17660 h t h10 _x6 h1 _x21 h3 _x35 h5 _x23 h6 _x36 _x31
  have h13 : ¬ p true 3 4 := fun t => c17661 h t _x41 _x6 _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c258 h _x6 t h14 h7 h0 h8
  have h16 : ¬ p false 0 2 := fun t => c194 h _x6 t h0 h3 h14 h11
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : ¬ p false 2 4 := fun t => c17662 h t h16 h14 h12 _x6 _x3 _x21 h4 h7 h8 _x19
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c645 h h1 _x23 h19 _x41 t h5
  have h21 : ¬ p true 0 6 := fun t => c691 h t h1 h5 _x35 h19 _x41
  have h22 : ¬ p true 1 2 := fun t => c127 h h17 h1 h5 _x31 t h19
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1410 h t h22 h6 h2 h21 _x36 h10 h20)
  have h24 : ¬ p true 2 3 := fun t => c67 h h1 h23 _x31 h9 h19 t
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h26 : ¬ p false 0 1 := fun t => c170 h _x6 t h3 h14 h25 h8
  have h27 : ¬ p false 1 5 := fun t => c836 h t h3 h14 h25 h8 _x21
  exact c1086 h h26 h16 _x3 h15 h27 h12 h4 _x19
theorem c17664 (_x1 : ¬ p false 0 1) (_x34 : p true 2 4) (_x2 : ¬ p false 0 2) (_x4 : ¬ p false 0 4) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c1086 h _x1 _x2 _x3 _x4 t _x14 _x17 _x19)
  have h5 : ¬ p true 2 3 := fun t => c67 h h1 h3 _x31 h2 _x34 t
  have h6 : ¬ p false 2 3 := fun t => c744 h h4 h0 t _x16 _x20 _x21
  exact c12 h h6 h5
theorem c17665 (_x39 : ¬ p true 3 6) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1411 h _x22 _x28 _x29 _x30 t _x36 _x39 _x41)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1407 h _x22 _x28 _x29 _x30 _x36 _x39 _x41 t)
  exact c671 h h0 _x24 _x33 _x34 _x40 h1
theorem c17666 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 4 6 := fun t => c17663 h t _x6 _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h5 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 0 4 := fun t => c258 h _x6 t _x16 h8 h0 h9
  have h12 : ¬ p false 0 2 := fun t => c190 h _x6 t h0 h8 _x16 h2
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h14 : ¬ p false 2 4 := fun t => c17662 h t h12 _x16 _x14 _x6 _x3 _x21 h5 h8 h9 _x19
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 1 2 := fun t => c127 h h13 h3 h6 _x31 t h15
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c17664 h t h15 h12 h11 _x16 _x14 h2 _x3 _x21 h5 _x19 _x31)
  have h18 : ¬ p false 2 3 := fun t => c142 h _x6 h17 h0 t _x16 h2
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 0 1 := fun t => c67 h h3 t _x31 h10 h15 h19
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c17665 h t h20 h19 h16 h15 h1 h3 h4 h7 _x36 h10)
  have h22 : ¬ p true 5 6 := fun t => c641 h h3 _x23 h15 h10 t h21
  have h23 : ¬ p true 0 6 := fun t => c723 h t h13 h10 _x35 h19 h21
  exact c1409 h h20 h16 h7 h4 h23 _x36 h1 h22
theorem c17667 (_x34 : p true 2 4) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c81 h _x24 _x23 t _x31 _x40 _x37
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c17486 h _x24 h0 _x37 _x35 _x38 t _x34 _x23 _x29 _x36 _x31)
  have h2 : ¬ p true 0 1 := fun t => c61 h _x24 t _x31 _x35 _x34 _x37
  have h3 : ¬ p true 5 6 := fun t => c641 h _x24 _x23 _x34 _x40 t h1
  have h4 : ¬ p true 0 6 := fun t => c639 h t _x23 _x34 _x40 _x38 h1
  exact c1409 h h2 h0 _x29 _x30 h4 _x36 _x41 h3
theorem c17668 (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c414 h _x4 _x1 t _x21 _x15 _x13
  have h1 : ¬ p false 3 6 := fun t => c162 h _x4 _x1 _x8 t _x15 _x13
  exact c16412 h _x19 _x9 _x12 h1 _x13 _x3 _x16 _x6 h0 _x15 _x14 _x4
theorem c17669 (_x22 : ¬ p true 0 1) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h2 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 4 6 := fun t => c17663 h t _x6 _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h7 : ¬ p false 3 4 := fun t => c17666 h t _x14 _x6 _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c17667 h t h8 h6 h5 h4 _x35 h3 _x23 h1 _x36 h0 _x31
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p true 1 2 := fun t => c81 h h5 _x23 t _x31 h0 h8
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h17 : ¬ p false 2 3 := fun t => c154 h _x6 h16 h14 t h10 h12
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p false 0 4 := fun t => c17668 h t h17 h16 h10 h7 _x14 _x6 _x3 _x21 h13 h14 h15 _x19
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c17598 h h8 h5 h18 h20 h4 t _x35 _x23 h1 _x36 h0 _x31
  have h22 : p true 0 6 := Classical.byContradiction (fun t => c1409 h _x22 h11 h1 h4 t _x36 h6 h21)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c1407 h _x22 h11 h1 h4 _x36 t h6 h21)
  exact c651 h h22 _x23 _x35 h0 h8 h23
theorem c17670 (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c17663 h t _x6 _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 3 4 := fun t => c17666 h t _x14 _x6 _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c17667 h t h12 h0 h2 h3 _x35 h6 _x23 h7 _x36 h10 _x31
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c17669 h t _x14 _x6 _x3 _x21 _x35 _x23 _x36 _x19 _x31)
  have h16 : ¬ p true 2 3 := fun t => c69 h _x23 h15 _x31 h10 h12 t
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c17592 h t h17 h1 h8 h9
  have h19 : ¬ p false 0 1 := fun t => c154 h _x6 t h8 h17 h14 h1
  have h20 : ¬ p false 0 2 := fun t => c202 h _x6 t h17 h8 h4 h1
  have h21 : ¬ p false 1 5 := fun t => c792 h t h8 h17 h14 h1 _x21
  exact c1086 h h19 h20 _x3 h18 h21 _x14 h5 _x19
theorem c17671 (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 4 6 := fun t => c17663 h t _x6 _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c17670 h t _x6 _x3 _x21 _x35 _x23 _x36 _x19 _x31)
  have h14 : ¬ p false 2 3 := fun t => c796 h h3 h9 t h13 _x21 h12
  have h15 : ¬ p false 0 4 := fun t => c466 h _x6 t h3 h0 h13 _x21
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c17660 h h13 t _x6 h1 _x21 h3 _x35 h5 _x23 h8 _x36 _x31)
  have h17 : ¬ p false 3 4 := fun t => c776 h h9 h0 h13 _x21 h12 t
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h20 : ¬ p true 0 6 := fun t => c723 h t h19 h10 _x35 h18 h16
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h22 : ¬ p true 0 1 := fun t => c69 h _x23 t _x31 h10 h21 h18
  have h23 : ¬ p true 1 2 := fun t => c141 h h7 h19 h21 h18 t _x31
  have h24 : ¬ p true 5 6 := fun t => c17598 h h21 h1 h18 h19 h2 t _x35 _x23 h8 _x36 h10 _x31
  exact c1409 h h22 h23 h8 h2 h20 _x36 h11 h24
theorem c17672 (_x37 : p true 3 4) (_x22 : ¬ p true 0 1) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : ¬ p false 0 6 := fun t => c17671 h t _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 1 2 := fun t => c81 h h3 _x23 t _x31 h11 _x37
  have h13 : ¬ p true 4 6 := fun t => c647 h h2 _x23 _x35 h7 _x37 t
  have h14 : ¬ p true 2 4 := fun t => c17667 h t _x37 h13 h3 h4 _x35 h7 _x23 h8 _x36 h11 _x31
  have h15 : ¬ p true 3 6 := fun t => c651 h h2 _x23 _x35 h11 _x37 t
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1407 h _x22 h12 h8 h4 _x36 h15 h13 t)
  have h20 : ¬ p false 0 2 := fun t => c164 h t h0 h9 h18 h16 h17
  have h21 : ¬ p false 0 4 := fun t => c162 h t h0 h9 h18 h10 h17
  have h22 : ¬ p false 2 5 := fun t => c824 h h5 h9 h18 _x21 t h17
  have h23 : ¬ p true 2 3 := fun t => c623 h h2 _x23 t _x37 h11 h19
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c1066 h h20 _x3 h21 h1 t h22 h6 _x19)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  exact c792 h h24 h9 h25 h17 h16 _x21
theorem c17673 (_x2 : p false 0 2) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c160 h _x2 _x1 _x8 _x16 t _x15
  have h1 : ¬ p false 3 6 := fun t => c172 h _x2 _x1 _x9 _x16 t _x15
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  exact c653 h _x24 _x23 _x35 _x40 h2 h3
theorem c17674 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c1066 h _x2 _x3 t _x6 _x10 _x14 _x17 _x19)
  have h2 : ¬ p false 4 6 := fun t => c17592 h h1 _x12 t _x8 _x15
  have h3 : ¬ p false 3 6 := fun t => c150 h h1 _x1 h0 _x15 t _x16
  have h4 : ¬ p false 1 6 := fun t => c178 h h1 _x1 t _x15 _x12 _x16
  exact c1869 h _x5 _x14 _x17 _x19 _x6 h4 h3 h2
theorem c17675 (_x12 : p false 2 3) (_x2 : ¬ p false 0 2) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 5 := fun t => c836 h t _x9 _x16 _x12 _x15 _x21
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c17674 h t h1 _x12 _x2 _x16 _x1 _x6 _x3 _x17 _x5 _x8 _x15 _x19)
  have h3 : ¬ p false 4 6 := fun t => c796 h _x9 _x8 _x12 h2 _x21 t
  have h4 : ¬ p false 3 6 := fun t => c774 h _x9 h0 h2 _x21 t _x16
  have h5 : ¬ p false 1 6 := fun t => c834 h t _x9 _x16 _x12 h2 _x21
  exact c1874 h _x5 h1 _x17 _x19 _x6 h5 h4 h3
theorem c17676 (_x39 : p true 3 6) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c723 h _x27 t _x40 _x35 _x33 _x39
  have h1 : ¬ p true 2 4 := fun t => c739 h _x27 _x26 _x40 t _x33 _x39
  have h2 : ¬ p true 1 2 := fun t => c371 h _x27 _x26 _x31 t _x33 _x39
  exact c1305 h _x22 h2 _x29 _x32 h0 h1 _x37 _x41
theorem c17677 (_x22 : ¬ p true 0 1) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 6 := fun t => c17671 h t _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h7 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h14 : ¬ p true 3 4 := fun t => c17672 h t _x22 _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 0 2 := fun t => c17673 h t h15 h13 h3 h5 _x35 _x23 h10 h11 h12
  have h17 : ¬ p false 2 3 := fun t => c17675 h t h16 h15 h13 h1 _x3 _x21 h5 h6 h7 h10 h11 _x19
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 4 6 := fun t => c675 h h2 h3 h18 _x35 h12 t
  have h20 : ¬ p true 1 6 := fun t => c359 h h2 h3 h18 _x35 _x31 t
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h22 : ¬ p false 2 5 := fun t => c776 h h10 h0 t _x21 h21 h15
  have h23 : ¬ p true 3 6 := fun t => c17676 h t h20 h19 h18 h14 _x22 h2 _x35 h8 h9 h12 _x31
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h25 : ¬ p false 0 4 := fun t => c150 h t h13 h0 h11 h24 h15
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c1066 h h16 _x3 h25 h1 t h22 h6 _x19)
  have h28 : ¬ p true 1 2 := fun t => c117 h h26 h3 h18 t _x31 h12
  have h29 : ¬ p false 2 4 := fun t => c804 h h27 h10 h15 t h11 _x21
  have h30 : ¬ p true 2 4 := fun t => c17665 h h23 _x22 h18 h28 t h19 h3 h4 h9 _x36 h12
  exact c13 h h29 h30
theorem c17678 (_x1 : p false 0 1) (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 0 2 := fun t => c17673 h t _x16 _x1 h1 _x9 _x35 _x23 _x8 _x15 h2
  have h4 : ¬ p false 0 4 := fun t => c150 h t _x1 h0 _x15 _x18 _x16
  exact c1066 h h3 _x3 h4 _x6 _x10 _x14 _x17 _x19
theorem c17679 (_x10 : ¬ p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c17678 h t _x10 _x14 _x18 _x16 _x6 _x3 _x9 _x35 _x17 _x23 _x8 _x15 _x19
  have h1 : ¬ p false 0 4 := fun t => c17144 h t _x8 h0
  exact c1071 h h0 _x3 h1 _x6 _x10 _x14 _x17 _x19
theorem c17680 (_x10 : p false 1 5) (_x16 : p false 3 4) (_x22 : p true 0 1) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c804 h _x10 _x8 _x16 t _x15 _x21
  have h1 : ¬ p false 2 3 := fun t => c836 h _x10 _x9 _x16 t _x15 _x21
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  exact c67 h _x24 _x22 _x31 _x40 h2 h3
theorem c17681 (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x17 : ¬ p false 3 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 5 := fun t => c774 h _x9 h0 t _x21 _x18 _x16
  exact c17679 h _x10 h1 _x19 _x18 _x16 _x6 _x3 _x9 _x35 _x17 _x23 _x8 _x15
theorem c17682 (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c17677 h t _x3 _x21 _x35 _x23 _x36 _x19 _x31)
  have h1 : ¬ p false 0 6 := fun t => c17671 h t _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p false 1 5 := fun t => c17680 h t _x16 h0 h3 _x21 h5 h8 h9 h10 _x31
  have h12 : ¬ p false 3 6 := fun t => c17681 h t h11 _x16 h1 _x3 _x21 h5 _x35 h6 _x23 h8 h9 _x19
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c333 h h3 _x23 _x35 _x31 t h13
  have h15 : ¬ p true 4 6 := fun t => c533 h h3 h0 _x31 h10 t h13
  have h16 : ¬ p true 2 3 := fun t => c287 h h2 h0 _x31 _x35 t h13
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : ¬ p false 2 5 := fun t => c834 h h17 h5 _x16 h19 t _x21
  have h21 : ¬ p false 0 4 := fun t => c17592 h t h19 h18 h8 h9
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c1071 h t _x3 h21 h1 h11 h20 h6 _x19)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c1066 h t _x3 h21 h1 h11 h20 h6 _x19)
  exact c17673 h h23 _x16 h22 h3 h5 _x35 _x23 h8 h9 h10
theorem c17683 (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p false 0 6 := fun t => c17671 h t _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c17677 h t _x3 _x21 _x35 _x23 _x36 _x19 _x31)
  have h12 : ¬ p false 3 4 := fun t => c17682 h t _x3 _x21 _x35 _x23 _x36 _x19 _x31
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c647 h h10 _x23 _x35 h3 h13 t
  have h15 : ¬ p true 2 4 := fun t => c17667 h t h13 h14 h8 h0 _x35 h3 _x23 h4 _x36 h7 _x31
  have h16 : ¬ p true 3 6 := fun t => c651 h h10 _x23 _x35 h7 h13 t
  have h17 : ¬ p true 2 3 := fun t => c69 h _x23 h11 _x31 h7 h13 t
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h22 : ¬ p false 0 4 := fun t => c17592 h t h21 h18 h5 h6
  have h23 : ¬ p false 2 5 := fun t => c796 h h1 h5 h21 t _x21 h18
  have h24 : ¬ p false 1 5 := fun t => c792 h t h5 h21 h19 h18 _x21
  have h25 : p false 0 1 := Classical.byContradiction (fun t => c1071 h t _x3 h22 h9 h24 h23 h2 _x19)
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c1066 h t _x3 h22 h9 h24 h23 h2 _x19)
  exact c164 h h26 h25 h5 h20 h18 h19
theorem c17684 (_x1 : p false 0 1) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 0 4 := fun t => c228 h t _x3 h2 h0 h1 h3
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 1 2 := fun t => c79 h h5 _x23 t _x31 _x38 _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p false 2 3 := fun t => c174 h _x3 _x1 h8 h3 h1 t
  have h10 : ¬ p false 2 4 := fun t => c168 h _x3 _x1 h8 t h1 h7
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : ¬ p true 0 1 := fun t => c69 h _x23 t _x31 _x40 _x37 h11
  exact c17485 h _x41 _x30 h6 h13 _x37 _x38 _x39 h12 _x23 _x29 _x36
theorem c17685 (_x37 : p true 3 4) (_x6 : ¬ p false 0 6) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c17683 h t _x21 _x35 _x23 _x36 _x19 _x31)
  have h3 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h11 : ¬ p true 4 6 := fun t => c647 h h1 _x23 _x35 h6 _x37 t
  have h12 : ¬ p true 3 6 := fun t => c651 h h1 _x23 _x35 h10 _x37 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h15 : ¬ p false 0 4 := fun t => c228 h t h2 h8 h0 h9 h13
  have h16 : ¬ p false 0 2 := fun t => c224 h h2 t h9 h13 h4 h8
  have h17 : ¬ p false 0 1 := fun t => c17684 h t h12 h11 _x37 h2 h3 h6 _x23 h7 _x36 h10 _x31
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c65 h _x23 h18 _x31 h6 _x37 t
  have h20 : ¬ p true 2 3 := fun t => c69 h _x23 h18 _x31 h10 _x37 t
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : ¬ p false 1 5 := fun t => c792 h t h8 h22 h21 h13 _x21
  have h24 : ¬ p false 2 5 := fun t => c17211 h h4 h22 h14 h5 t _x19 h16 h13 _x6 h8 h17
  exact c1076 h h17 h16 h15 _x6 h23 h24 h5 _x19
theorem c17686 (_x2 : p false 0 2) (_x25 : p true 0 4) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c224 h _x3 _x2 _x15 t _x9 _x8
  have h1 : ¬ p false 1 6 := fun t => c220 h _x3 _x2 _x15 t _x9 _x16
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c453 h _x25 _x23 _x35 _x31 h3 h2
theorem c17687 (_x1 : p false 0 1) (_x18 : p false 3 6) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 2 4 := fun t => c168 h _x3 _x1 h2 t _x15 _x18
  have h4 : ¬ p false 4 6 := fun t => c152 h _x3 _x1 h0 _x15 t h1
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h7 : ¬ p true 3 6 := fun t => c643 h _x26 _x23 h5 h6 t _x38
  have h8 : ¬ p true 0 3 := fun t => c691 h _x27 t _x38 _x35 h5 h6
  have h9 : ¬ p true 1 6 := fun t => c447 h _x27 _x23 h5 _x40 _x31 t
  have h10 : ¬ p true 1 2 := fun t => c435 h _x27 _x23 t _x31 _x40 h6
  have h11 : ¬ p true 2 3 := fun t => c627 h _x27 _x23 t _x38 _x40 h6
  have h12 : ¬ p true 0 1 := fun t => c407 h _x27 t _x31 _x35 h5 h6
  exact c1255 h h12 h10 _x30 h9 h8 h11 _x37 h7
theorem c17688 (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 3 4 := fun t => c17685 h t _x6 _x21 _x35 _x23 _x36 _x19 _x31
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c17683 h t _x21 _x35 _x23 _x36 _x19 _x31)
  have h5 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h15 : ¬ p false 0 4 := fun t => c248 h t h4 _x18 h13 h0 h6
  have h16 : ¬ p false 2 5 := fun t => c774 h h6 h0 t _x21 _x18 h2
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h18 : ¬ p false 0 2 := fun t => c17686 h t h17 h2 h4 h6 _x35 _x23 h12 h13 _x31
  have h19 : ¬ p false 0 1 := fun t => c17687 h t _x18 h1 h3 h4 h5 _x35 h8 h10 _x23 h13 h14 _x31
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c1076 h h19 h18 h15 _x6 t h16 h7 _x19)
  have h22 : ¬ p false 2 4 := fun t => c804 h h21 h12 h2 t h13 _x21
  have h23 : ¬ p false 2 3 := fun t => c836 h h21 h6 h2 t h13 _x21
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h23 t)
  exact c63 h h17 h20 _x31 h8 h25 h24
theorem c17689 (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 1 4 := fun t => c17659 h t _x35 _x23 _x36 _x19 _x31
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h3 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h7 : ¬ p false 0 4 := fun t => c17144 h t h4 _x1
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c1076 h _x1 t h7 _x6 _x10 _x14 h2 _x19)
  exact c17686 h h8 h6 _x16 _x3 h1 _x35 _x23 h4 h5 _x31
theorem c17690 (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p true 2 4 := fun t => c639 h h4 _x23 t h3 h2 h5
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c17689 h t _x14 _x10 _x16 _x6 _x3 _x35 _x23 _x36 _x19 _x31)
  have h11 : ¬ p false 4 6 := fun t => c152 h _x3 h10 h0 h9 t _x16
  have h12 : ¬ p false 1 6 := fun t => c180 h _x3 h10 t h9 h7 _x16
  exact c1869 h h8 _x14 h1 _x19 _x6 h12 _x18 h11
theorem c17691 (_x6 : ¬ p false 0 6) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x19 : ¬ p false 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c17683 h t _x21 _x35 _x23 _x36 _x19 _x31)
  have h2 : ¬ p false 3 5 := fun t => c17632 h t _x23 _x36 _x19 _x31
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p false 0 5 := fun t => c17536 h t _x23 _x36 _x19 _x31
  have h5 : ¬ p true 1 3 := fun t => c17445 h t _x36 _x19 _x31
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p true 3 4 := fun t => c17685 h t _x6 _x21 _x35 _x23 _x36 _x19 _x31
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c17688 h t _x6 _x21 _x35 _x23 _x36 _x19 _x31
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c639 h h9 _x23 t h8 h3 h13
  have h15 : ¬ p false 1 5 := fun t => c6083 h h6 t _x21 h7 h0 h13 h11 _x23 h3 h9
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c17690 h t h15 h12 h11 _x6 h1 _x35 _x23 _x36 _x19 _x31)
  have h18 : ¬ p false 4 6 := fun t => c776 h h6 h0 h17 _x21 t h11
  have h19 : ¬ p false 1 6 := fun t => c802 h t h6 h11 h16 h17 _x21
  exact c1874 h h4 h15 h2 _x19 _x6 h19 h12 h18
theorem c17692 (_x27 : p true 0 6) (_x1 : p false 0 1) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c647 h _x27 _x23 _x35 _x38 _x37 t
  have h1 : ¬ p true 3 6 := fun t => c651 h _x27 _x23 _x35 _x40 _x37 t
  exact c17684 h _x1 h1 h0 _x37 _x3 _x30 _x38 _x23 _x29 _x36 _x40 _x31
theorem c17693 (_x39 : ¬ p true 3 6) (_x10 : ¬ p false 1 5) (_x27 : ¬ p true 0 6) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x17 : ¬ p false 3 5) (_x5 : ¬ p false 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 3 4 := fun t => c242 h _x6 _x3 t h2 h0 h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 2 4 := fun t => c230 h _x6 _x3 h6 h2 t h3
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 h1 h5 h8
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c17684 h h10 _x39 t h5 _x3 _x30 h1 _x23 _x29 _x36 _x40 _x31)
  have h13 : ¬ p false 0 4 := fun t => c248 h t _x3 h11 h3 h0 h2
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c17638 h h13 t _x10 _x3 h4 _x6 _x14 _x17 _x5 h6 h3)
  have h16 : ¬ p true 1 2 := fun t => c79 h h14 _x23 t _x31 h1 h5
  have h17 : ¬ p false 2 3 := fun t => c234 h _x6 _x3 t h0 h2 h15
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c1410 h h9 h16 _x29 _x30 _x27 _x36 _x39 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  exact c629 h h14 _x23 h19 h1 h18 h12
theorem c17694 (_x39 : p true 3 6) (_x27 : ¬ p true 0 6) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x3 : p false 0 3) (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x29 : ¬ p true 1 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 1 := fun t => c65 h _x23 t _x31 _x38 _x37 _x34
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p true 4 6 := fun t => c643 h _x26 _x23 _x34 t _x39 _x38
  have h5 : ¬ p true 5 6 := fun t => c637 h _x26 _x23 _x34 _x37 _x39 t
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c1409 h h1 t _x29 _x30 _x27 _x36 h4 h5)
  have h8 : ¬ p false 0 4 := fun t => c228 h t _x3 h2 h0 h3 h6
  have h9 : ¬ p true 0 4 := fun t => c79 h t _x23 h7 _x31 _x38 _x37
  exact c4 h h8 h9
end A5.SevenCert
