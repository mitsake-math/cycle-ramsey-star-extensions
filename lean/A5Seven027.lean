import A5Seven026
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c6004 (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x11 : p false 1 6) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 3 4 := fun t => c191 h _x27 _x23 _x28 _x29 t _x41
  have h2 : ¬ p true 1 4 := fun t => c203 h _x27 _x23 _x33 _x29 t _x41
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c1810 h _x25 h2 t h1 _x26 _x31 _x35 _x42)
  have h5 : ¬ p false 0 3 := fun t => c564 h _x5 t _x16 h3 _x11 h0
  have h6 : ¬ p true 0 3 := fun t => c227 h _x27 t _x29 _x28 h4 _x41
  exact c3 h h5 h6
theorem c6005 (_x35 : ¬ p true 2 5) (_x25 : ¬ p true 0 4) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 h0 t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 1 3 := fun t => c596 h _x5 h3 _x16 t _x11 h2
  have h5 : ¬ p true 0 5 := fun t => c379 h _x27 t h0 _x29 _x28 _x36
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h10 : ¬ p true 4 6 := fun t => c6004 h t _x35 _x25 _x11 h5 h1 _x28 _x31 _x5 _x16 h8 _x23 _x27 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c6001 h t h10 _x25 _x35 h5 _x39 h1 _x31 _x23 _x27 _x29)
  have h13 : ¬ p false 1 2 := fun t => c486 h _x5 h3 h11 _x11 t h9
  have h14 : ¬ p false 0 2 := fun t => c452 h h3 t h9 h6 _x11 h11
  have h15 : ¬ p false 0 3 := fun t => c568 h _x5 t _x16 h11 _x11 h6
  have h16 : ¬ p true 1 4 := fun t => c195 h _x27 _x23 _x28 t h12 _x39
  have h17 : ¬ p true 0 1 := fun t => c5884 h _x36 h3 h12 _x5 _x23 h0 t _x27 _x29
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h20 : ¬ p false 2 6 := fun t => c472 h _x5 h3 h18 _x11 t h9
  have h21 : ¬ p false 2 4 := fun t => c426 h h3 h19 _x11 h2 h9 t
  exact c1429 h h14 h13 h21 h20 h15 h4 _x17 _x18
theorem c6006 (_x14 : p false 2 5) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 _x11 _x21 _x14 t
  have h1 : ¬ p false 2 6 := fun t => c420 h _x4 _x1 _x11 t _x14 _x19
  have h2 : ¬ p false 1 2 := fun t => c486 h _x5 _x4 _x20 _x11 t _x14
  exact c1429 h _x2 h2 h0 h1 _x3 _x8 _x17 _x18
theorem c6007 (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c1434 h _x2 t _x13 _x14 _x3 _x8 _x17 _x18)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1419 h _x2 _x13 _x14 t _x3 _x8 _x17 _x18)
  exact c468 h _x5 _x4 _x9 h0 h1 _x21
theorem c6008 (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c6006 h t _x2 _x20 _x3 _x1 _x8 _x4 _x18 _x11 _x21 _x19 _x5 _x17
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c6007 h t h0 _x2 _x9 _x3 _x8 _x4 _x18 _x21 _x5 _x17)
  have h2 : ¬ p false 1 2 := fun t => c476 h _x5 _x4 h1 t _x11 _x21
  have h3 : ¬ p false 2 6 := fun t => c480 h _x5 _x4 h1 t _x11 _x10
  exact c1424 h _x2 h2 h0 h3 _x3 _x8 _x17 _x18
theorem c6009 (_x9 : p false 1 4) (_x20 : p false 4 6) (_x17 : ¬ p false 3 5) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x5 : p false 0 5) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c6008 h t _x9 _x20 _x3 _x1 _x8 _x4 _x18 _x11 _x21 _x10 _x19 _x5 _x17)
  have h1 : ¬ p false 2 4 := fun t => c416 h h0 _x1 _x10 _x21 _x20 t
  have h2 : ¬ p false 1 2 := fun t => c432 h _x5 h0 t _x9 _x20 _x21
  have h3 : ¬ p false 2 6 := fun t => c458 h _x5 h0 t _x11 _x9 _x19
  have h4 : ¬ p false 2 5 := fun t => c452 h _x4 h0 t _x10 _x11 _x20
  exact c1414 h h2 h1 h4 h3 _x3 _x8 _x17 _x18
theorem c6010 (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c6009 h t _x20 _x17 _x3 _x1 _x8 _x4 _x18 _x11 _x21 _x10 _x19 _x5
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c211 h _x27 _x23 t h1 _x29 _x39
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 1 2 := fun t => c476 h _x5 _x4 h3 t _x11 _x21
  have h5 : ¬ p false 2 6 := fun t => c480 h _x5 _x4 h3 t _x11 _x10
  have h6 : ¬ p false 2 5 := fun t => c422 h _x5 _x1 _x11 _x20 h3 t
  have h7 : ¬ p false 0 2 := fun t => c448 h _x5 t h3 _x20 _x11 _x10
  exact c1424 h h7 h4 h6 h5 _x3 _x8 _x17 _x18
theorem c6011 (_x25 : ¬ p true 0 4) (_x18 : ¬ p false 3 6) (_x11 : p false 1 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 h0 t
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 1 3 := fun t => c596 h _x5 h6 _x16 t _x11 h2
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c6005 h t _x25 _x18 _x11 _x36 _x39 _x28 _x31 _x5 _x16 _x23 _x17 _x27 _x29)
  have h9 : ¬ p true 0 1 := fun t => c267 h _x27 t _x28 h8 h0 _x39
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c548 h t h10 _x11 h2 _x19 _x16
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c6010 h t h11 h10 h7 h6 _x18 _x11 _x39 h2 h3 _x19 _x5 _x23 _x17 _x27 _x29
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c203 h _x27 _x23 h5 _x29 t h14
  have h16 : ¬ p true 2 4 := fun t => c691 h _x27 h12 h0 h8 t h14
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : ¬ p false 1 2 := fun t => c476 h _x5 h6 h18 t _x11 h2
  have h20 : ¬ p false 2 6 := fun t => c480 h _x5 h6 h18 t _x11 h3
  have h21 : ¬ p false 0 2 := fun t => c444 h _x5 t h18 h17 _x11 h2
  have h22 : ¬ p false 2 5 := fun t => c426 h h6 h10 _x11 h2 t h18
  exact c1424 h h21 h19 h22 h20 h11 h7 _x17 _x18
theorem c6012 (_x36 : p true 2 6) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h2 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h3 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c6000 h t _x28 h3 h2 _x5 h1 _x23 h0 _x6 _x29)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 5 6 := fun t => c311 h h5 _x23 _x28 _x29 h0 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 0 5 := fun t => c379 h h5 t h0 _x29 _x28 _x36
  have h13 : ¬ p true 1 6 := fun t => c6003 h t _x36 h4 _x28 h3 h9 _x5 h1 _x23 h0 _x6 _x29
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c5996 h h14 _x36 t h8 h9 _x5 h1 h10 h0 _x6 _x29
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c6011 h t h15 h14 _x36 h4 _x28 h3 h9 _x5 h1 _x23 _x17 h5 _x29)
  have h17 : ¬ p true 3 4 := fun t => c259 h h5 h16 t _x29 _x28 _x36
  have h18 : ¬ p true 2 4 := fun t => c255 h h5 h16 t _x28 _x29 h4
  have h19 : ¬ p true 1 4 := fun t => c251 h h5 h16 t _x28 h11 h4
  have h20 : ¬ p true 4 6 := fun t => c193 h h16 _x23 _x28 _x29 h4 t
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c1790 h h19 h18 h17 h20 h12 h3 t h6)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h25 : ¬ p false 0 2 := fun t => c444 h _x5 t h21 h22 h14 h7
  have h26 : ¬ p false 0 3 := fun t => c564 h _x5 t h1 h22 h14 h7
  have h27 : ¬ p true 0 1 := fun t => c267 h h5 t _x28 h23 h0 h4
  have h28 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h27)
  have h29 : ¬ p false 2 5 := fun t => c422 h _x5 h28 h14 h24 h21 t
  have h30 : ¬ p false 2 6 := fun t => c418 h _x5 h28 h14 t h21 h9
  have h31 : ¬ p false 1 2 := fun t => c384 h _x5 h28 t h21 h24 h7
  have h32 : ¬ p false 1 3 := fun t => c504 h _x5 h28 t h1 h24 h7
  exact c1424 h h25 h31 h29 h30 h26 h32 _x17 h15
theorem c6013 (_x25 : p true 0 4) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c6012 h t _x28 _x5 _x23 _x17 _x6 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h4 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h5 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c6000 h t _x28 h5 h4 _x5 h3 _x23 h2 _x6 _x29)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 5 6 := fun t => c311 h h7 _x23 _x28 _x29 h2 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c255 h h7 _x25 t _x28 _x29 h6
  have h14 : ¬ p true 1 4 := fun t => c251 h h7 _x25 t _x28 h12 h6
  have h15 : ¬ p true 4 6 := fun t => c193 h _x25 _x23 _x28 _x29 h6 t
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h19 : ¬ p false 0 1 := fun t => c396 h _x5 t h17 h16 h1 h9
  have h20 : ¬ p false 1 3 := fun t => c804 h h10 t h3 h16 h1 h9
  have h21 : ¬ p false 0 2 := fun t => c462 h _x5 t h1 h18 h17 h10
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h23 : ¬ p true 2 5 := fun t => c267 h h7 h22 _x28 t h2 h6
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h25 : ¬ p false 3 6 := fun t => c840 h h10 h17 h3 t h1 h24
  have h26 : p false 0 4 := Classical.byContradiction (fun t => c979 h h19 h21 t _x6 h20 h11 _x17 h25)
  have h27 : ¬ p false 1 6 := fun t => c480 h _x5 h26 h16 h1 t h10
  have h28 : ¬ p true 3 4 := fun t => c5879 h _x28 h5 h0 h26 t _x5 h21 _x17 h19 _x6 _x29
  have h29 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  have h30 : p true 0 5 := Classical.byContradiction (fun t => c1790 h h14 h13 h28 h15 t h5 h23 h8)
  exact c319 h h30 _x23 _x28 h29 h6 h2
theorem c6014 (_x11 : ¬ p false 1 6) (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 5 6 := fun t => c311 h h1 _x23 _x28 _x29 _x38 t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : ¬ p true 2 5 := fun t => c335 h h1 _x23 t _x38 _x29 h7
  have h9 : ¬ p true 0 5 := fun t => c319 h t _x23 _x28 h7 _x39 _x38
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c6002 h t _x25 h8 h7 h9 _x39 h2 _x31 h6 _x23 h1 _x29)
  have h12 : ¬ p false 3 6 := fun t => c720 h _x5 h0 _x16 t _x15 h10
  have h13 : ¬ p true 3 4 := fun t => c191 h h1 _x23 _x28 _x29 t h11
  have h14 : ¬ p true 1 4 := fun t => c203 h h1 _x23 h6 _x29 t h11
  have h15 : ¬ p true 0 1 := fun t => c5999 h h11 h13 t _x25 h8 h9 h2 _x31 h6 _x23 h1 _x29
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h18 : ¬ p false 0 2 := fun t => c400 h t h17 h16 _x19 h3 _x15
  have h19 : ¬ p false 1 2 := fun t => c468 h _x5 h0 h16 t _x15 h3
  have h20 : ¬ p false 2 4 := fun t => c396 h _x5 h17 h16 t _x15 h3
  have h21 : ¬ p false 4 6 := fun t => c408 h h0 h17 h4 h10 _x15 t
  exact c1586 h h18 h19 h5 h20 _x6 _x11 h12 h21
theorem c6015 (_x28 : p true 1 2) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 5 6 := fun t => c311 h h6 _x23 _x28 _x29 h5 t
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c6000 h t _x28 h0 h2 _x5 h4 _x23 h5 _x6 _x29)
  have h10 : ¬ p true 2 6 := fun t => c6012 h t _x28 _x5 _x23 _x17 _x6 _x29
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p true 0 4 := fun t => c6013 h t _x28 _x5 _x23 _x17 _x6 _x29
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c6014 h t h12 h11 h9 _x28 h0 h3 _x5 h4 _x23 h5 _x6 _x29)
  have h15 : ¬ p false 2 4 := fun t => c480 h _x5 h13 t h11 h14 h1
  have h16 : ¬ p false 3 6 := fun t => c600 h _x5 h13 h4 t h14 h1
  have h17 : ¬ p false 1 3 := fun t => c596 h _x5 h13 h4 t h14 h8
  have h18 : ¬ p false 0 2 := fun t => c460 h h13 t h11 h14 h1 h3
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h20 : ¬ p true 1 4 := fun t => c211 h h6 _x23 h19 t _x29 h9
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 0 3 := fun t => c564 h _x5 t h4 h21 h14 h8
  have h23 : ¬ p false 2 5 := fun t => c472 h _x5 h13 h21 h14 h11 t
  exact c6007 h h15 h23 h18 h21 h22 h17 h13 h16 h8 _x5 _x17
theorem c6016 (_x11 : p false 1 6) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c480 h _x5 _x4 t _x15 _x11 _x10
  have h1 : ¬ p false 0 2 := fun t => c460 h _x4 t _x15 _x11 _x10 _x19
  have h2 : ¬ p false 2 5 := fun t => c472 h _x5 _x4 _x9 _x11 _x15 t
  exact c1568 h h1 _x12 h0 h2 _x6 _x18 _x20 _x21
theorem c6017 (_x4 : p false 0 4) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h7 : ¬ p false 3 6 := fun t => c778 h h3 h1 _x15 t h6 h5
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 _x23
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p false 4 6 := fun t => c488 h _x5 _x4 t _x15 h1 h3
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c203 h h11 _x23 h10 _x29 t h13
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c468 h _x5 _x4 h15 h1 _x15 t
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p false 1 6 := fun t => c6016 h t h16 h15 h12 _x4 h7 _x15 h3 h5 _x5 h9 _x6
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c335 h h11 _x23 t h8 _x29 h19
  have h21 : ¬ p true 0 1 := fun t => c309 h _x23 t h19 h17 h8 h10
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h21)
  have h24 : ¬ p false 1 3 := fun t => c138 h _x5 _x4 h6 t h1 h22
  have h25 : ¬ p false 0 3 := fun t => c4223 h h15 h12 h18 h5 h1 h22 _x6 _x5 _x4 t h23
  exact c1729 h h25 h24 h9 _x17 _x6 h18 h12 h16
theorem c6018 (_x32 : p true 1 6) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c6017 h t _x15 _x5 _x23 _x17 _x6 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h9 : ¬ p false 3 6 := fun t => c778 h h5 h3 _x15 t h8 h7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p false 2 3 := fun t => c5792 h t _x29 h11 _x23
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h15 : ¬ p true 2 5 := fun t => c335 h h14 _x23 t h11 _x29 _x32
  have h16 : ¬ p true 4 6 := fun t => c205 h h1 _x23 h13 _x29 _x32 t
  have h17 : ¬ p true 1 4 := fun t => c209 h h1 _x23 h13 h10 _x32 t
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : ¬ p false 0 2 := fun t => c462 h _x5 t _x15 h19 h20 h5
  have h22 : ¬ p false 1 3 := fun t => c808 h h5 t h8 h19 _x15 h18
  have h23 : ¬ p false 0 1 := fun t => c390 h _x5 t h3 _x15 h19 h7
  exact c979 h h23 h21 h0 _x6 h22 h12 _x17 h9
theorem c6019 (_x9 : p false 1 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c6018 h t _x15 _x5 _x23 _x17 _x6 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h5 : ¬ p false 1 3 := fun t => c806 h h1 t h4 h3 _x14 _x15
  have h6 : ¬ p false 0 4 := fun t => c6017 h t _x15 _x5 _x23 _x17 _x6 _x29
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c778 h h11 h9 _x15 t h4 h3
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h15 : ¬ p false 2 3 := fun t => c5792 h t _x29 h14 _x23
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h18 : ¬ p false 0 2 := fun t => c458 h _x5 t _x15 h1 _x9 h3
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c979 h t h18 h6 _x6 h5 h15 _x17 h12)
  have h20 : ¬ p false 2 4 := fun t => c418 h _x5 h19 h1 _x15 t h3
  have h21 : ¬ p false 4 6 := fun t => c402 h _x5 h19 _x9 t _x15 _x14
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h24 : ¬ p true 5 6 := fun t => c707 h h17 h7 h22 h16 h14 t
  have h25 : ¬ p true 2 5 := fun t => c711 h h17 h7 h22 t h14 h13
  have h26 : ¬ p true 1 4 := fun t => c211 h h17 _x23 h22 t _x29 h13
  have h27 : ¬ p true 0 5 := fun t => c643 h t _x23 h22 h23 h13 h14
  have h28 : ¬ p true 0 1 := fun t => c155 h h17 t _x29 h16 h22 h23
  exact c1349 h h28 h8 h26 h0 h27 h25 h2 h24
theorem c6020 (_x14 : p false 2 5) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c6018 h t _x15 _x5 _x23 _x17 _x6 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c6017 h t _x15 _x5 _x23 _x17 _x6 _x29
  have h3 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h10 : ¬ p false 3 6 := fun t => c778 h h6 h4 _x15 t h9 h8
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p false 2 3 := fun t => c5792 h t _x29 h11 _x23
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h15 : ¬ p false 1 3 := fun t => c806 h h1 t h9 h8 _x14 _x15
  have h16 : ¬ p false 1 4 := fun t => c6019 h t _x14 _x15 _x5 _x23 _x17 _x6 _x29
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c203 h h14 _x23 h13 _x29 h17 t
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h20 : ¬ p false 0 1 := fun t => c390 h _x5 t h4 _x15 h19 h8
  have h21 : ¬ p false 0 2 := fun t => c438 h _x5 t h4 h1 h19 h8
  exact c979 h h20 h21 h2 _x6 h15 h12 _x17 h10
theorem c6021 (_x15 : p false 2 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h7 _x23
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p false 3 6 := fun t => c778 h h3 h1 _x15 t h6 h5
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c6017 h t _x15 _x5 _x23 _x17 _x6 _x29
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p false 2 5 := fun t => c6020 h t _x15 _x5 _x23 _x17 _x6 _x29
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c649 h h14 _x23 h16 h7 h12 t
  have h18 : ¬ p true 2 4 := fun t => c711 h h10 h14 t h16 h7 h12
  have h19 : ¬ p true 1 4 := fun t => c103 h h14 _x23 h16 h7 _x29 t
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h23 : ¬ p false 0 2 := fun t => c462 h _x5 t _x15 h20 h22 h3
  have h24 : ¬ p false 0 1 := fun t => c390 h _x5 t h1 _x15 h20 h5
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1 h h24 t)
  have h26 : p false 1 3 := Classical.byContradiction (fun t => c979 h h24 h23 h13 _x6 t h8 _x17 h11)
  have h27 : ¬ p true 5 6 := fun t => c275 h h10 h25 _x29 h9 h16 t
  have h28 : ¬ p false 5 6 := fun t => c804 h h3 h26 h6 h21 _x15 t
  exact c21 h h28 h27
theorem c6022 (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x35 : p true 2 5) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 4 6 := fun t => c649 h _x25 _x23 _x35 _x38 _x39 t
  have h1 : ¬ p true 3 4 := fun t => c719 h _x27 _x25 t _x38 _x35 _x36
  have h2 : ¬ p true 2 4 := fun t => c711 h _x27 _x25 t _x35 _x38 _x39
  exact c1297 h _x22 _x28 _x31 _x32 h2 h1 _x40 h0
theorem c6023 (_x41 : ¬ p true 4 6) (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x18 : ¬ p false 3 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c1299 h _x22 _x28 _x31 _x32 _x25 t _x40 _x41)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c1298 h _x22 _x28 _x31 _x32 _x25 t _x40 _x41)
  have h9 : ¬ p false 0 3 := fun t => c568 h _x5 t _x16 h6 h2 h3
  have h10 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 h7 h8 h5 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c596 h _x5 h0 _x16 t h2 h11
  exact c6009 h _x9 h6 _x17 h9 h1 h12 h0 _x18 h2 h11 h3 h4 _x5
theorem c6024 (_x9 : p false 1 4) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x18 : ¬ p false 3 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c6023 h t _x9 _x25 _x22 _x32 _x18 _x28 _x31 _x40 _x5 _x16 _x23 _x17 h7)
  have h9 : ¬ p true 3 4 := fun t => c647 h h7 _x23 h3 h6 t h8
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c1301 h _x22 _x28 _x31 _x32 _x25 t h9 _x40)
  have h11 : ¬ p true 0 3 := fun t => c691 h h7 t h6 h3 h10 h8
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c564 h _x5 h12 _x16 _x9 h2 t
  have h14 : ¬ p false 4 6 := fun t => c568 h _x5 h12 _x16 t h2 h5
  have h15 : ¬ p false 0 2 := fun t => c4881 h h0 h12 h1 t
  have h16 : ¬ p false 2 4 := fun t => c124 h _x5 h12 _x16 t h4 h5
  exact c1568 h h15 _x12 h16 _x14 _x6 _x18 h14 h13
theorem c6025 (_x14 : ¬ p false 2 5) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p false 2 6 := fun t => c6021 h t _x5 _x23 _x17 _x6 _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h4 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h5 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h7 _x23
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 1 6 := fun t => c335 h h10 _x23 h11 h7 _x29 t
  have h13 : ¬ p true 0 1 := fun t => c279 h h10 t _x29 h7 h11 h2
  have h14 : ¬ p true 0 4 := fun t => c6022 h t h13 h12 h11 h0 h2 h3 h4 h5 _x23 h7 h10
  have h15 : ¬ p false 1 4 := fun t => c6024 h t h14 h13 h12 _x14 _x18 h3 h4 h5 _x5 h6 h8 _x23 _x17 _x6
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c203 h h10 _x23 h9 _x29 h16 t
  have h18 : ¬ p true 2 4 := fun t => c211 h h10 _x23 t h16 _x29 h0
  exact c1299 h h13 h3 h4 h12 h14 h18 h5 h17
theorem c6026 (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c6025 h t _x18 _x5 _x23 _x17 _x6 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p false 2 6 := fun t => c6021 h t _x5 _x23 _x17 _x6 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h8 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p false 2 3 := fun t => c5792 h t _x29 h11 _x23
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h16 : ¬ p false 1 6 := fun t => c486 h _x5 h15 h0 t h6 h1
  have h17 : ¬ p false 1 3 := fun t => c138 h _x5 h15 h10 t h6 h1
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : ¬ p true 2 5 := fun t => c335 h h14 _x23 t h11 _x29 h18
  have h20 : ¬ p true 0 5 := fun t => c339 h t _x23 h4 h18 _x29 h11
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c6002 h _x41 _x25 h19 h18 h20 h2 t h7 h13 _x23 h14 _x29)
  have h22 : ¬ p true 0 1 := fun t => c309 h _x23 t h18 h21 h11 h13
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h24 : ¬ p false 0 3 := fun t => c32 h t h23 h6 h1 h9 h10
  have h25 : ¬ p false 5 6 := fun t => c388 h h15 h23 h6 h1 t h0
  exact c1730 h h24 h17 h12 _x17 _x6 h16 h3 h25
theorem c6027 (_x13 : p false 2 4) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c422 h _x5 _x1 t _x20 _x13 _x14
  have h1 : ¬ p false 5 6 := fun t => c384 h _x5 _x1 _x7 _x13 _x20 t
  have h2 : ¬ p false 1 3 := fun t => c38 h _x5 _x1 t _x16 _x13 _x14
  exact c1730 h _x3 h2 _x12 _x17 _x6 h0 _x15 h1
theorem c6028 (_x22 : ¬ p true 0 1) (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c6025 h t _x18 _x5 _x23 _x17 _x6 _x29)
  have h2 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p false 2 6 := fun t => c6021 h t _x5 _x23 _x17 _x6 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c6026 h t _x41 _x18 _x5 _x23 _x17 _x6 _x29)
  have h11 : ¬ p true 1 4 := fun t => c253 h h9 h10 t _x29 h6 h8
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c122 h _x5 t h0 h12 h3 h1
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h17 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h19 : ¬ p false 2 4 := fun t => c6027 h t h18 h13 h15 h1 h7 h3 _x5 h0 h5 _x17 _x6
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c707 h h9 h10 h20 h6 h4 t
  have h22 : ¬ p true 1 6 := fun t => c233 h h10 h14 _x29 t h8 h20
  have h23 : ¬ p true 0 5 := fun t => c713 h t h10 h20 h8 h16 h4
  exact c1349 h _x22 h2 h11 h22 h23 _x35 h17 h21
theorem c6029 (_x35 : ¬ p true 2 5) (_x41 : ¬ p true 4 6) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p false 2 6 := fun t => c6021 h t _x5 _x23 _x17 _x6 _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c6026 h t _x41 _x18 _x5 _x23 _x17 _x6 _x29)
  have h7 : ¬ p true 1 4 := fun t => c253 h h5 h6 t _x29 h2 h4
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c6025 h t _x18 _x5 _x23 _x17 _x6 _x29)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h12 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c6028 h t _x35 _x41 _x18 _x5 _x23 _x17 _x6 _x29)
  have h17 : ¬ p true 5 6 := fun t => c281 h _x23 h16 _x29 h0 t h4
  have h18 : ¬ p true 2 4 := fun t => c163 h h6 h16 _x29 h11 h4 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h21 : ¬ p false 0 2 := fun t => c432 h _x5 t h13 h8 h9 h19
  have h22 : ¬ p false 1 3 := fun t => c776 h t h13 h10 h19 h9 h15
  have h23 : ¬ p false 0 1 := fun t => c384 h _x5 t h13 h20 h9 h19
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c979 h h23 h21 t _x6 h22 h1 _x17 _x18)
  have h25 : ¬ p false 1 6 := fun t => c486 h _x5 h24 h9 t h13 h10
  have h26 : ¬ p true 3 4 := fun t => c5884 h h4 h24 t _x5 _x23 h0 h16 h5 _x29
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  have h28 : p true 0 5 := Classical.byContradiction (fun t => c1790 h h7 h18 h26 _x41 t h14 _x35 h17)
  exact c339 h h28 _x23 h4 h27 _x29 h0
theorem c6030 (_x41 : ¬ p true 4 6) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : ¬ p false 2 6 := fun t => c6021 h t _x5 _x23 _x17 _x6 _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h4 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h5 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c6026 h t _x41 _x18 _x5 _x23 _x17 _x6 _x29)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c6029 h t _x41 _x18 _x5 _x23 _x17 _x6 _x29)
  have h10 : ¬ p true 1 6 := fun t => c335 h h7 _x23 h9 h6 _x29 t
  have h11 : ¬ p true 0 1 := fun t => c279 h h7 t _x29 h6 h9 h2
  exact c6022 h h8 h11 h10 h9 h0 h2 h3 h4 h5 _x23 h6 h7
theorem c6031 (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x41 : p true 4 6) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 2 5 := fun t => c649 h _x25 _x23 t _x38 _x39 _x41
  have h3 : ¬ p true 5 6 := fun t => c629 h _x25 _x23 h1 _x38 t _x41
  have h4 : ¬ p true 1 6 := fun t => c205 h _x25 _x23 h1 _x29 t _x41
  have h5 : ¬ p true 0 5 := fun t => c727 h t _x25 _x41 _x36 h1 _x38
  exact c1349 h _x22 _x28 _x30 h4 h5 h2 _x40 h3
theorem c6033 (_x13 : p false 2 4) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x15 : ¬ p false 2 6) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c138 h _x5 _x4 _x16 t _x7 _x14
  have h1 : ¬ p false 4 6 := fun t => c6027 h _x13 _x1 _x3 t _x14 _x15 _x7 _x5 _x16 _x12 _x17 _x6
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1731 h _x3 h0 _x12 _x17 _x6 t _x15 h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c1728 h _x3 h0 _x12 _x17 _x6 _x15 h1 t)
  exact c476 h _x5 _x4 _x13 _x7 h2 h3
theorem c6034 (_x22 : ¬ p true 0 1) (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c6025 h t _x18 _x5 _x23 _x17 _x6 _x29)
  have h2 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c6030 h t _x18 _x5 _x23 _x17 _x6 _x29)
  have h9 : ¬ p true 1 4 := fun t => c203 h h7 _x23 h6 _x29 t h8
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c122 h _x5 t h0 h10 h3 h1
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h14 : ¬ p false 2 6 := fun t => c6021 h t _x5 _x23 _x17 _x6 _x29
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h18 : ¬ p true 0 4 := fun t => c6031 h t _x22 h9 h8 h13 h15 h2 h16 _x23 h4 _x29
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c6033 h t h19 h17 h11 h1 h14 h3 _x5 h0 h5 _x17 _x6
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 0 5 := fun t => c643 h t _x23 h21 h8 h13 h4
  have h23 : ¬ p true 2 5 := fun t => c691 h h7 h12 h4 t h21 h8
  have h24 : ¬ p true 1 6 := fun t => c217 h h12 _x23 h21 h8 t _x29
  have h25 : ¬ p true 5 6 := fun t => c645 h h12 _x23 h21 h8 t h4
  exact c1349 h _x22 h2 h9 h24 h22 h23 h16 h25
theorem c6035 (_x18 : ¬ p false 3 6) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c6021 h t _x5 _x23 _x17 _x6 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c6030 h t _x18 _x5 _x23 _x17 _x6 _x29)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c6034 h t _x18 _x5 _x23 _x17 _x6 _x29)
  have h12 : ¬ p true 5 6 := fun t => c281 h _x23 h11 _x29 h5 t h1
  have h13 : ¬ p true 2 4 := fun t => c165 h _x23 h11 _x29 h9 h10 t
  have h14 : ¬ p true 2 5 := fun t => c279 h h8 h11 _x29 h5 t h1
  have h15 : ¬ p true 0 4 := fun t => c157 h t h11 _x29 h7 h1 h10
  have h16 : ¬ p true 3 4 := fun t => c161 h _x23 h11 _x29 t h10 h1
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5999 h h10 h16 h11 h15 h14 t h12 h4 h7 _x23 h8 _x29)
  have h21 : ¬ p false 1 6 := fun t => c476 h _x5 h19 h18 h3 t h17
  have h22 : ¬ p true 1 6 := fun t => c339 h h20 _x23 h1 t _x29 h5
  exact c11 h h21 h22
theorem c6036 (_x21 : p false 5 6) (_x14 : p false 2 5) (_x11 : ¬ p false 1 6) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x7 : p false 1 2) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 2 4 := fun t => c756 h _x10 _x7 t _x16 _x18 _x21
  have h3 : ¬ p false 1 4 := fun t => c774 h t _x7 _x14 _x21 _x18 _x16
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h5 : ¬ p true 0 4 := fun t => c257 h _x27 t h4 h1 _x29 h0
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c138 h _x5 h6 _x16 t _x7 _x14
  have h8 : ¬ p false 0 1 := fun t => c534 h h6 t _x10 _x21 _x18 _x16
  have h9 : ¬ p false 0 2 := fun t => c654 h h6 t _x14 _x21 _x18 _x16
  exact c1180 h h8 h7 h3 _x11 h9 _x12 h2 _x15
theorem c6037 (_x5 : p false 0 5) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 4 5 := fun t => c5984 h t _x5 _x23 _x17 _x6 _x29
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 1 5 := fun t => c5991 h t _x5 _x23 _x17 _x6 _x29
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p true 1 2 := fun t => c6015 h t _x5 _x23 _x17 _x6 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c6021 h t _x5 _x23 _x17 _x6 _x29
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c6035 h t _x5 _x23 _x17 _x6 _x29)
  have h14 : ¬ p false 1 6 := fun t => c5996 h t h12 h13 h8 h6 _x5 h0 h2 h1 _x6 _x29
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c335 h h4 _x23 t h1 _x29 h15
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c6036 h t h17 h14 h13 h11 h10 h8 _x5 h0 h2 h4 _x29
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 0 1 := fun t => c309 h _x23 t h15 h19 h1 h3
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p false 0 3 := fun t => c32 h t h21 h10 h17 h6 h0
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c1730 h h22 t h2 _x17 _x6 h14 h11 h18)
  have h24 : ¬ p false 0 4 := fun t => c138 h _x5 t h0 h23 h10 h17
  have h25 : ¬ p false 4 6 := fun t => c510 h _x5 h21 h23 h13 t h6
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h27 : p true 4 6 := Classical.byContradiction (fun t => c20 h h25 t)
  exact c629 h h26 _x23 h3 h1 h19 h27
theorem c6038 (_x32 : p true 1 6) (_x7 : p false 1 2) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 1 5 := fun t => c327 h _x27 _x23 h1 _x38 t _x32
  have h3 : ¬ p true 4 5 := fun t => c605 h _x27 _x25 t _x38 _x29 _x32
  have h4 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 _x38
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  exact c778 h h5 _x7 h7 _x18 _x16 h6
theorem c6039 (_x14 : p false 2 5) (_x7 : p false 1 2) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c6038 h t _x7 _x25 _x18 _x26 _x16 _x23 _x38 _x27 _x29
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 4 5 := fun t => c770 h h1 _x7 _x14 t _x16 _x18
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c83 h _x26 _x23 h3 _x29 t h5
  have h7 : ¬ p true 2 6 := fun t => c725 h _x27 _x25 h5 _x38 h3 t
  have h8 : ¬ p true 1 5 := fun t => c85 h _x25 _x23 h3 _x29 t h5
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  exact c840 h h11 h9 _x16 _x18 h10 _x14
theorem c6040 (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x7 : p false 1 2) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h4 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c6039 h t _x7 _x25 _x18 h5 h3 _x23 h1 h2 _x29
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c103 h _x25 _x23 h7 h1 _x29 t
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h13 : ¬ p false 4 5 := fun t => c778 h h12 _x7 h0 _x18 h3 t
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c627 h h2 _x23 h11 h1 h14 t
  have h16 : ¬ p true 1 2 := fun t => c73 h _x25 _x23 t _x29 h1 h14
  have h17 : ¬ p true 0 1 := fun t => c37 h _x25 t _x29 h11 h7 h14
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c5977 h t _x31 h16 _x36 _x18 h14 h3 _x23 _x17 h2 _x29)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h17)
  have h21 : ¬ p true 2 4 := fun t => c707 h h2 _x25 t h11 h1 h19
  have h22 : ¬ p false 0 3 := fun t => c152 h t h20 _x7 h0 h18 h3
  have h23 : ¬ p false 0 2 := fun t => c172 h t h20 h9 h3 _x18 h0
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c1062 h h23 h22 _x4 _x6 h6 _x17 h13 t)
  exact c756 h h12 _x7 h24 h3 _x18 h25
theorem c6041 (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x7 : p false 1 2) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h3 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 2 5 := fun t => c6039 h t _x7 _x25 _x18 h4 h2 _x23 h0 h1 _x29
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c103 h _x25 _x23 h6 h0 _x29 t
  have h8 : ¬ p true 1 6 := fun t => c6038 h t _x7 _x25 _x18 h4 h2 _x23 h0 h1 _x29
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c6040 h t _x36 _x4 _x7 _x25 _x18 _x23 _x17 _x6 _x29)
  have h12 : ¬ p true 5 6 := fun t => c323 h h1 _x23 h10 _x29 h11 t
  have h13 : ¬ p true 4 5 := fun t => c85 h _x25 _x23 h10 _x29 h11 t
  have h14 : ¬ p true 2 4 := fun t => c137 h h4 _x25 t h10 _x29 h11
  have h15 : ¬ p true 3 6 := fun t => c331 h h1 _x23 h6 h11 _x29 t
  have h16 : ¬ p true 3 4 := fun t => c99 h _x25 _x23 h6 h11 _x29 t
  exact c1837 h h7 h14 h16 h13 h8 _x36 h15 h12
theorem c6042 (_x4 : ¬ p false 0 4) (_x7 : p false 1 2) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h3 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p false 2 5 := fun t => c6039 h t _x7 _x25 _x18 h4 h2 _x23 h1 h0 _x29
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c6038 h t _x7 _x25 _x18 h4 h2 _x23 h1 h0 _x29
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c6041 h t _x4 _x7 _x25 _x18 _x23 _x17 _x6 _x29)
  have h11 : ¬ p true 1 5 := fun t => c373 h h0 h4 t _x29 h9 h10
  have h12 : ¬ p true 4 5 := fun t => c725 h h0 _x25 t h1 h9 h10
  have h13 : ¬ p true 1 2 := fun t => c379 h h0 h4 h1 _x29 t h10
  have h14 : ¬ p true 4 6 := fun t => c727 h h4 _x25 t h10 h9 h1
  have h15 : ¬ p true 0 1 := fun t => c279 h h0 t _x29 h1 h6 h10
  have h16 : ¬ p true 3 4 := fun t => c719 h h0 _x25 t h1 h6 h10
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c1297 h h15 h13 h11 h7 t h16 h12 h14)
  have h22 : ¬ p false 2 6 := fun t => c778 h h17 _x7 t _x18 h2 h18
  have h23 : ¬ p false 0 3 := fun t => c532 h t h20 h17 h18 h19 _x18
  have h24 : ¬ p true 5 6 := fun t => c707 h h0 _x25 h21 h9 h1 t
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c912 h h23 _x4 h3 _x6 h8 t h5 h22)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  exact c756 h h17 _x7 h25 h2 _x18 h26
theorem c6043 (_x36 : p true 2 6) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x16 : p false 3 4) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c373 h _x27 _x26 t _x29 _x33 _x36
  have h1 : ¬ p true 4 5 := fun t => c725 h _x27 _x25 t _x38 _x33 _x36
  have h2 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 _x38 _x29 t _x36
  have h3 : ¬ p true 4 6 := fun t => c727 h _x26 _x25 t _x36 _x33 _x38
  have h4 : ¬ p true 0 1 := fun t => c279 h _x27 t _x29 _x38 _x35 _x36
  have h5 : ¬ p true 3 4 := fun t => c719 h _x27 _x25 t _x38 _x35 _x36
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c1297 h h4 h2 h0 _x32 t h5 h1 h3)
  have h9 : ¬ p false 5 6 := fun t => c534 h _x4 h7 h6 t _x18 _x16
  have h10 : ¬ p true 5 6 := fun t => c707 h _x27 _x25 h8 _x33 _x38 t
  exact c21 h h9 h10
theorem c6044 (_x7 : p false 1 2) (_x25 : p true 0 4) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 1 6 := fun t => c6038 h t _x7 _x25 _x18 h1 h2 _x23 h3 h6 _x29
  have h8 : ¬ p false 2 5 := fun t => c6039 h t _x7 _x25 _x18 h1 h2 _x23 h3 h6 _x29
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c103 h _x25 _x23 h9 h3 _x29 t
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c6042 h t _x7 _x25 _x18 _x23 _x17 _x6 _x29)
  have h12 : ¬ p true 2 6 := fun t => c6043 h t h11 h9 h7 _x25 _x18 h1 h2 h5 h3 h6 _x29
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c150 h h11 t _x7 h13 _x18 h2
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c37 h _x25 h15 _x29 h5 h9 t
  have h17 : ¬ p true 2 4 := fun t => c43 h _x25 h15 _x29 h3 h9 t
  have h18 : ¬ p true 5 6 := fun t => c275 h h6 h15 _x29 h5 h9 t
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h20 : ¬ p false 1 5 := fun t => c778 h t _x7 h13 _x18 h2 h19
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c331 h h6 _x23 h9 h21 _x29 t
  have h23 : ¬ p true 3 4 := fun t => c99 h _x25 _x23 h9 h21 _x29 t
  exact c1837 h h10 h17 h23 h16 h7 h12 h22 h18
theorem c6045 (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c379 h _x27 _x26 _x38 _x29 _x28 t
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c381 h _x27 _x26 _x38 h2 _x28 t
  have h4 : ¬ p true 5 6 := fun t => c311 h _x27 _x23 _x28 _x29 _x38 t
  have h5 : ¬ p true 3 6 := fun t => c315 h _x27 _x23 _x28 _x31 _x38 t
  have h6 : ¬ p true 3 4 := fun t => c5935 h _x28 _x31 _x26 _x34 t _x23 _x38 _x27 _x29
  exact c1837 h _x30 _x34 h6 _x40 h3 h0 h5 h4
theorem c6046 (_x25 : p true 0 4) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 1 2 := fun t => c6044 h t _x25 _x18 _x23 _x17 _x6 _x29
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c311 h h6 _x23 h8 _x29 h3 t
  have h10 : ¬ p true 4 5 := fun t => c73 h _x25 _x23 h8 _x29 h3 t
  have h11 : ¬ p true 2 4 := fun t => c135 h h1 _x25 t h8 _x29 h3
  have h12 : ¬ p true 1 4 := fun t => c131 h h1 _x25 t h8 h5 h3
  have h13 : ¬ p true 1 6 := fun t => c381 h h6 h1 h3 h5 h8 t
  have h14 : ¬ p true 2 6 := fun t => c379 h h6 h1 h3 _x29 h8 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : ¬ p true 1 5 := fun t => c6045 h t h12 h11 h10 h8 h1 _x23 h3 h6 _x29
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c852 h h16 h18 t h15 h2 _x18
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : ¬ p true 3 6 := fun t => c375 h h6 h1 h20 h8 _x29 t
  have h22 : ¬ p true 3 4 := fun t => c139 h h1 _x25 t _x29 h8 h20
  exact c1837 h h12 h11 h22 h10 h13 h14 h21 h9
theorem c6047 (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 2 6 := fun t => c379 h h3 h1 h2 _x29 _x28 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c381 h h3 h1 h2 h7 _x28 t
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p true 0 4 := fun t => c6046 h t _x18 _x23 _x17 _x6 _x29
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : ¬ p false 0 2 := fun t => c460 h h11 t h5 h9 _x10 h12
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h15 : ¬ p true 5 6 := fun t => c311 h h3 _x23 _x28 _x29 h2 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c534 h h11 t _x10 h16 _x18 h14
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h19 : ¬ p false 2 5 := fun t => c852 h h9 _x10 t h18 h14 _x18
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c5874 h h19 h13 _x17 h17 _x6 h10 t h9 _x29
  have h22 : ¬ p true 3 6 := fun t => c375 h h3 h1 h20 _x28 _x29 t
  exact c1842 h h10 _x34 h21 _x40 h8 h4 h22 h15
theorem c6048 (_x40 : ¬ p true 4 5) (_x10 : p false 1 5) (_x28 : p true 1 2) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c6046 h t _x18 _x23 _x17 _x6 _x29
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p true 5 6 := fun t => c311 h h4 _x23 _x28 _x29 h3 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 0 1 := fun t => c534 h h1 t _x10 h6 _x18 h2
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h h7 t)
  have h9 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c379 h h4 h10 h3 _x29 _x28 t
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c381 h h4 h10 h3 h14 _x28 t
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c6047 h t _x40 _x10 _x28 _x18 _x23 _x17 _x6 _x29)
  have h17 : ¬ p true 1 4 := fun t => c91 h h10 _x23 h16 t _x29 h3
  have h18 : ¬ p true 3 4 := fun t => c27 h h10 h8 _x28 h16 t h3
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c1847 h h0 h17 h18 _x40 h15 h11 t h5)
  have h21 : ¬ p false 2 5 := fun t => c840 h _x10 h19 h2 _x18 h12 t
  have h22 : ¬ p true 2 5 := fun t => c375 h h4 h10 t _x28 _x29 h20
  exact c14 h h21 h22
theorem c6049 (_x10 : p false 1 5) (_x28 : p true 1 2) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 2 6 := fun t => c379 h h3 h1 h2 _x29 _x28 t
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c311 h h3 _x23 _x28 _x29 h2 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h2 _x23
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c381 h h3 h1 h2 h9 _x28 t
  have h11 : ¬ p true 0 4 := fun t => c6046 h t _x18 _x23 _x17 _x6 _x29
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h14 : ¬ p false 0 1 := fun t => c534 h h12 t _x10 h7 _x18 h13
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h h14 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c6048 h t _x10 _x28 _x18 _x23 _x17 _x6 _x29)
  have h17 : ¬ p true 1 4 := fun t => c83 h h1 _x23 h9 _x29 t h16
  have h18 : ¬ p true 2 4 := fun t => c45 h _x23 h15 _x29 h2 h16 t
  have h19 : ¬ p true 3 4 := fun t => c23 h h1 h15 _x28 h9 t h16
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c1857 h h11 h17 h18 h19 h10 h4 t h6)
  have h22 : ¬ p false 2 5 := fun t => c840 h _x10 h20 h13 _x18 h5 t
  have h23 : ¬ p true 2 5 := fun t => c375 h h3 h1 t _x28 _x29 h21
  exact c14 h h22 h23
theorem c6050 (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x10 : ¬ p false 1 5) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x25 : ¬ p true 0 4) (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c83 h h4 _x23 h7 _x29 t _x40
  have h9 : ¬ p true 3 4 := fun t => c71 h h4 _x23 h3 _x29 t _x40
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c1857 h _x25 h8 t h9 _x32 _x36 _x39 _x42)
  have h12 : ¬ p true 0 1 := fun t => c45 h _x23 t _x29 h5 _x40 h11
  have h13 : ¬ p true 0 3 := fun t => c97 h t _x23 h11 _x40 h0 _x29
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 0 2 := fun t => c172 h t h14 h10 _x16 _x18 h1
  have h17 : ¬ p false 4 5 := fun t => c520 h h15 h14 h10 t h2 _x18
  have h18 : ¬ p false 2 4 := fun t => c168 h h15 h14 h10 t h1 _x18
  exact c1536 h h16 _x7 h6 h18 _x5 _x10 _x17 h17
theorem c6051 (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c91 h _x26 _x23 _x34 t _x29 _x38
  have h1 : ¬ p true 3 4 := fun t => c95 h _x26 _x23 _x34 t _x29 _x31
  exact c1847 h _x25 h0 h1 _x40 _x32 _x36 _x39 _x42
theorem c6052 (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c6046 h t _x18 _x23 _x17 _x6 _x29
  have h1 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 5 6 := fun t => c311 h h7 _x23 h8 _x29 h4 t
  have h10 : ¬ p true 1 6 := fun t => c381 h h7 h2 h4 h6 h8 t
  have h11 : ¬ p true 2 6 := fun t => c379 h h7 h2 h4 _x29 h8 t
  have h12 : ¬ p false 1 5 := fun t => c6049 h t h8 _x18 _x23 _x17 _x6 _x29
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c315 h h7 _x23 h8 h13 h4 t
  have h15 : ¬ p true 4 5 := fun t => c6050 h t h14 h12 h11 h10 h9 _x7 h0 _x18 h1 h3 _x23 _x17 _x29
  have h16 : ¬ p true 2 4 := fun t => c6051 h t h15 h14 h13 h11 h10 h9 h0 h2 _x23 h4 _x29
  have h17 : ¬ p true 3 4 := fun t => c5935 h h8 h13 h2 h16 t _x23 h4 h7 _x29
  exact c1842 h h0 h16 h17 h15 h10 h11 h14 h9
theorem c6053 (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c6046 h t _x18 _x23 _x17 _x6 _x29
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c6052 h t _x18 _x23 _x17 _x6 _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 1 6 := fun t => c327 h h7 _x23 h6 h4 _x31 t
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c198 h h1 t h2 h9 _x18 h3
  have h11 : ¬ p true 5 6 := fun t => c323 h h7 _x23 h6 _x29 _x31 t
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : ¬ p false 0 1 := fun t => c150 h h1 t h2 h12 _x18 h3
  have h14 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h17 : ¬ p false 2 5 := fun t => c770 h h9 h2 t h16 h3 _x18
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c5874 h h17 h10 _x17 h13 _x6 h0 t h9 _x29
  have h20 : ¬ p true 3 6 := fun t => c331 h h7 _x23 h18 _x31 _x29 t
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c1842 h h0 t h19 _x40 h8 _x36 h20 h11)
  exact c6051 h h21 _x40 h20 _x31 _x36 h8 h11 h0 h15 _x23 h4 _x29
theorem c6054 (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c6046 h t _x18 _x23 _x17 _x6 _x29
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c6052 h t _x18 _x23 _x17 _x6 _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 0 1 := fun t => c150 h h1 t h2 h4 _x18 h3
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h9 _x23
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : ¬ p true 1 6 := fun t => c327 h h12 _x23 h11 h9 _x31 t
  have h14 : ¬ p true 5 6 := fun t => c323 h h12 _x23 h11 _x29 _x31 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c6053 h t _x31 _x36 _x18 _x23 _x17 _x6 _x29)
  have h17 : ¬ p true 1 4 := fun t => c83 h h8 _x23 h11 _x29 t h16
  have h18 : ¬ p true 3 4 := fun t => c69 h _x23 h6 _x31 h16 t h11
  have h19 : ¬ p true 2 4 := fun t => c45 h _x23 h6 _x29 h9 h16 t
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c1857 h h0 h17 h19 h18 h13 _x36 t h14)
  have h22 : ¬ p false 2 5 := fun t => c774 h h20 h2 t h15 _x18 h3
  have h23 : ¬ p true 2 5 := fun t => c331 h h12 _x23 t _x31 _x29 h21
  exact c14 h h22 h23
theorem c6055 (_x36 : ¬ p true 2 6) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c6052 h t _x18 _x23 _x17 _x6 _x29)
  have h1 : ¬ p true 0 4 := fun t => c6046 h t _x18 _x23 _x17 _x6 _x29
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h1)
  have h3 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p false 0 1 := fun t => c150 h h2 t h0 h10 _x18 h5
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c6054 h t _x36 _x18 _x23 _x17 _x6 _x29
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c778 h h14 h0 h10 _x18 h5 t
  have h16 : ¬ p true 1 2 := fun t => c6049 h h14 t _x18 _x23 _x17 _x6 _x29
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : ¬ p true 1 4 := fun t => c83 h h4 _x23 h8 _x29 t h17
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c5977 h t h13 h16 _x36 _x18 h17 h5 _x23 _x17 h9 _x29)
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : ¬ p true 2 5 := fun t => c275 h h9 h12 _x29 h8 t h19
  have h22 : ¬ p false 2 5 := fun t => c840 h h14 h20 h5 _x18 h10 t
  exact c14 h h22 h21
theorem c6056 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x7 : p false 1 2) (_x25 : ¬ p true 0 4) (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 4 6 := fun t => c627 h _x27 _x23 h2 h0 _x40 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 3 4 := fun t => c741 h _x27 h5 _x40 t h2 _x36
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p true 1 6 := fun t => c339 h h5 _x23 _x36 t _x29 h0
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c198 h h7 t _x7 h9 _x18 _x16
  have h11 : ¬ p true 1 5 := fun t => c373 h _x27 h5 t _x29 h2 _x36
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p true 1 2 := fun t => c379 h _x27 h5 h0 _x29 t _x36
  have h14 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 h0 _x42 _x36
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h14)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c1300 h h14 h13 h11 h8 _x25 t h6 h3)
  have h17 : ¬ p false 5 6 := fun t => c534 h h7 h15 h12 t _x18 _x16
  have h18 : ¬ p false 2 6 := fun t => c150 h h7 h15 _x7 t _x18 _x16
  have h19 : ¬ p true 0 3 := fun t => c671 h _x27 t h2 h16 _x40 _x42
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c580 h h7 h20 _x18 h9 h12 t
  have h22 : ¬ p false 2 4 := fun t => c148 h h20 h15 _x7 t h4 _x18
  exact c1518 h h10 h1 h22 h18 _x5 _x17 h21 h17
theorem c6057 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x7 : p false 1 2) (_x25 : ¬ p true 0 4) (_x18 : p false 3 6) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 1 5 := fun t => c373 h _x27 h3 t _x29 h2 _x36
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p true 5 6 := fun t => c6056 h t _x40 _x36 _x7 _x25 _x18 _x5 _x16 _x23 _x17 _x27 _x29
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : ¬ p false 2 4 := fun t => c756 h h5 _x7 t _x16 _x18 h8
  have h10 : ¬ p false 0 1 := fun t => c534 h h6 t h5 h8 _x18 _x16
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  exact c45 h _x23 h12 _x29 h0 _x40 h11
theorem c6058 (_x34 : p true 2 4) (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x25 : ¬ p true 0 4) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 4 6 := fun t => c735 h _x27 _x26 _x38 _x33 _x34 t
  have h1 : ¬ p true 3 4 := fun t => c683 h _x27 _x24 t _x34 _x35 _x42
  exact c1298 h _x22 _x28 _x31 _x32 _x25 h1 _x40 h0
theorem c6059 (_x18 : p false 3 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 3 := fun t => c5792 h t _x29 h3 _x23
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 0 4 := fun t => c6046 h t _x18 _x23 _x17 _x6 _x29
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c6052 h t _x18 _x23 _x17 _x6 _x29)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c6055 h t _x18 _x23 _x17 _x6 _x29)
  have h11 : ¬ p true 1 5 := fun t => c373 h h6 h1 t _x29 h5 h10
  have h12 : ¬ p true 1 2 := fun t => c379 h h6 h1 h3 _x29 t h10
  have h13 : ¬ p true 1 6 := fun t => c339 h h1 _x23 h10 t _x29 h3
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p true 4 5 := fun t => c6057 h t h10 h9 h7 _x18 h0 h2 _x23 _x17 h6 _x29
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c580 h h8 t _x18 h15 h14 h17
  have h19 : ¬ p false 2 5 := fun t => c770 h h15 h9 t h17 h2 _x18
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : ¬ p true 0 1 := fun t => c279 h h6 t _x29 h3 h21 h10
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h24 : ¬ p false 5 6 := fun t => c534 h h8 h23 h14 t _x18 h2
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h26 : ¬ p true 2 4 := fun t => c6058 h t h25 h22 h21 h20 h16 h13 h12 h11 h7 h1 h5 h3 h6
  have h27 : p true 4 6 := Classical.byContradiction (fun t => c1299 h h22 h12 h11 h13 h7 h26 h16 t)
  exact c5414 h h1 h7 h26 h27 h11 h10 h12 h16 h22 _x29 _x23 h3
theorem c6060 (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c339 h _x26 _x23 _x36 t _x29 _x38
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c1299 h _x22 _x28 _x31 h0 _x25 _x34 _x40 t)
  exact c5414 h _x26 _x25 _x34 h1 _x31 _x36 _x28 _x40 _x22 _x29 _x23 _x38
theorem c6061 (_x25 : ¬ p true 0 4) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 _x42 _x36
  have h1 : ¬ p true 1 6 := fun t => c339 h _x26 _x23 _x36 t _x29 _x38
  have h2 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 _x38 _x29 t _x36
  have h3 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c373 h _x27 _x26 t _x29 h4 _x36
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c6060 h t _x25 h0 _x40 h2 h5 _x36 _x26 _x23 _x38 _x29)
  have h7 : ¬ p true 4 6 := fun t => c735 h _x27 _x26 _x38 h4 h6 t
  have h8 : ¬ p true 3 4 := fun t => c635 h _x27 _x23 h6 t _x38 _x42
  exact c1298 h h0 h2 h5 h1 _x25 h8 _x40 h7
theorem c6062 (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c339 h _x26 _x23 _x36 t _x29 _x38
  have h1 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 _x38 _x29 t _x36
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 1 5 := fun t => c373 h _x27 _x26 t _x29 h3 _x36
  have h5 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 _x38 _x42 _x36
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c6061 h t _x42 _x40 _x36 _x26 _x23 _x38 _x27 _x29)
  have h7 : ¬ p true 2 4 := fun t => c713 h _x26 h6 t _x36 _x39 _x38
  have h8 : ¬ p true 4 6 := fun t => c727 h _x26 h6 t _x36 h3 _x38
  have h9 : ¬ p true 3 4 := fun t => c717 h _x26 h6 t h3 _x36 _x42
  exact c1297 h h5 h1 h4 h0 h7 h9 _x40 h8
theorem c6063 (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x7 : p false 1 2) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p true 2 4 := fun t => c713 h h4 _x25 t _x36 h3 h6
  have h9 : ¬ p true 2 5 := fun t => c6022 h _x25 _x22 _x32 t h3 _x36 _x28 _x31 _x40 _x23 h6 h7
  have h10 : ¬ p true 4 6 := fun t => c727 h h4 _x25 t _x36 h5 h6
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h14 : ¬ p false 0 2 := fun t => c428 h t h0 h2 _x21 h1 h11
  have h15 : ¬ p false 1 3 := fun t => c802 h h2 t _x16 h11 h12 _x21
  have h16 : ¬ p false 0 4 := fun t => c388 h t h0 _x7 h12 _x21 h13
  exact c964 h h14 h16 _x5 _x6 h15 _x12 _x17 _x18
theorem c6064 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c6062 h t _x40 _x36 h5 h3 _x23 h1 h0 _x29
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c339 h h3 _x23 _x36 t _x29 h1
  have h9 : ¬ p true 1 2 := fun t => c379 h h0 h3 h1 _x29 t _x36
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c373 h h0 h3 t _x29 h11 _x36
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h14 : ¬ p true 0 4 := fun t => c6063 h t _x22 h7 _x40 h8 h9 h12 _x36 _x7 h4 h2 h13 h10 _x23 _x17 _x6
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c6060 h t h14 _x22 _x40 h9 h12 _x36 h3 _x23 h1 _x29)
  have h16 : ¬ p true 4 6 := fun t => c735 h h0 h3 h1 h11 h15 t
  have h17 : ¬ p true 3 4 := fun t => c737 h h0 h3 h1 t h15 _x36
  exact c1298 h _x22 h9 h12 h8 h14 h17 _x40 h16
theorem c6065 (_x20 : p false 4 6) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c388 h _x4 t _x7 _x14 _x21 _x20
  have h1 : ¬ p false 1 3 := fun t => c776 h t _x7 _x14 _x21 _x20 _x16
  exact c974 h h0 _x2 _x5 _x6 h1 _x12 _x17 _x18
theorem c6066 (_x4 : p false 0 4) (_x14 : p false 2 5) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h6 : ¬ p false 0 2 := fun t => c440 h _x4 t _x7 _x11 _x21 _x19
  have h7 : ¬ p false 4 6 := fun t => c6065 h t h6 _x4 _x14 _x21 _x7 h0 h2 h3 h5 _x17 _x6
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c165 h _x23 _x22 _x29 h1 h8 t
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 0 1 := fun t => c426 h _x4 t _x11 _x21 _x14 h10
  have h12 : ¬ p false 1 3 := fun t => c802 h _x11 t h3 h10 _x14 _x21
  exact c974 h h11 h6 h2 _x6 h12 h5 _x17 h0
theorem c6067 (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c339 h h2 _x23 _x36 t _x29 h0
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h8 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p true 5 6 := fun t => c6062 h t _x40 _x36 h6 h2 _x23 h0 h10 _x29
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c6064 h t _x40 _x36 _x7 _x23 _x17 _x6 _x29)
  have h15 : ¬ p true 2 5 := fun t => c279 h h10 h14 _x29 h0 t _x36
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c6066 h t h16 h14 h13 h11 h4 _x7 _x23 _x17 _x6 _x29
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c713 h h2 h18 t _x36 h6 h0
  have h20 : ¬ p true 4 6 := fun t => c727 h h2 h18 t _x36 h9 h0
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h23 : ¬ p false 1 3 := fun t => c802 h h4 t h7 h21 h16 h13
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c969 h t h17 h1 _x6 h23 h8 _x17 h5)
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c964 h t h17 h1 _x6 h23 h8 _x17 h5)
  exact c424 h h25 h24 h4 h22 h11 h16
theorem c6068 (_x36 : p true 2 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 1 5 := fun t => c373 h h8 h3 t _x29 h7 _x36
  have h10 : ¬ p true 1 2 := fun t => c379 h h8 h3 h5 _x29 t _x36
  have h11 : ¬ p true 1 6 := fun t => c339 h h3 _x23 _x36 t _x29 h5
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c6067 h t _x36 _x7 _x23 _x17 _x6 _x29)
  have h14 : ¬ p true 4 6 := fun t => c627 h h8 _x23 h7 h5 h13 t
  have h15 : ¬ p true 0 4 := fun t => c725 h h8 t h13 h5 h7 _x36
  have h16 : ¬ p true 3 4 := fun t => c741 h h8 h3 h13 t h7 _x36
  have h17 : ¬ p true 2 4 := fun t => c639 h h8 _x23 t h13 h5 h1
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1300 h t h10 h9 h11 h15 h17 h16 h14)
  have h21 : ¬ p true 5 6 := fun t => c281 h _x23 h20 _x29 h5 t _x36
  have h22 : ¬ p true 2 5 := fun t => c279 h h8 h20 _x29 h5 t _x36
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h25 : ¬ p false 0 2 := fun t => c436 h h19 t _x7 h12 h23 h18
  exact c6065 h h18 h25 h19 h24 h23 _x7 h0 h2 h4 h6 _x17 _x6
theorem c6069 (_x14 : p false 2 5) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h1 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 h4 _x23
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : ¬ p false 0 1 := fun t => c388 h _x4 t _x7 _x14 _x21 _x20
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c6065 h _x20 t _x4 _x14 _x21 _x7 h0 h1 h3 h5 _x17 _x6)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h11 : ¬ p false 1 5 := fun t => c436 h _x4 h9 _x7 t _x21 _x20
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c327 h h7 _x23 h6 h4 h12 t
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c6066 h _x4 _x14 h10 _x21 t h14 _x7 _x23 _x17 _x6 _x29
  have h16 : ¬ p false 1 4 := fun t => c456 h _x4 h9 _x14 _x21 h14 t
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  exact c83 h h2 _x23 h6 _x29 h18 h17
theorem c6070 (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 1 := fun t => c414 h _x4 t _x10 _x21 _x15 _x13
  have h1 : ¬ p false 1 3 := fun t => c804 h _x10 t _x16 _x13 _x15 _x21
  exact c974 h h0 _x2 _x5 _x6 h1 _x12 _x17 _x18
theorem c6071 (_x21 : p false 5 6) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c6068 h t _x7 _x23 _x17 _x6 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p false 2 5 := fun t => c6069 h t _x21 _x20 _x4 _x7 _x23 _x17 _x6 _x29
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 1 5 := fun t => c331 h h8 _x23 h10 t _x29 h3
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c436 h _x4 t _x7 h12 _x21 _x20
  have h14 : ¬ p false 2 4 := fun t => c6070 h t h13 h12 _x21 _x4 h1 h2 h4 h5 h7 _x17 _x6
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c639 h h8 _x23 h15 t h6 h3
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c788 h t _x7 h1 _x21 h17 h5
  have h19 : ¬ p false 0 1 := fun t => c392 h _x4 t _x7 h1 _x21 h17
  exact c5872 h h18 _x7 h12 h4 h17 h1 h7 h13 _x17 h19 _x6
theorem c6072 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x42 : p true 5 6) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 1 5 := fun t => c323 h h0 _x23 h3 _x29 t _x42
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h7 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c974 h _x1 _x2 h7 _x6 t h2 _x17 h6)
  have h11 : ¬ p true 2 5 := fun t => c275 h h0 h9 _x29 h3 t _x42
  have h12 : ¬ p false 2 5 := fun t => c808 h h5 h10 h8 _x20 _x15 t
  exact c14 h h12 h11
theorem c6073 (_x34 : p true 2 4) (_x22 : ¬ p true 0 1) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c639 h _x27 _x23 _x34 t _x38 _x39
  exact c6058 h _x34 _x42 _x22 _x35 _x24 h0 _x32 _x28 _x31 _x25 _x26 _x33 _x38 _x27
theorem c6074 (_x1 : p false 0 1) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p true 1 5 := fun t => c323 h _x27 _x23 h1 _x29 t _x42
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p true 1 6 := fun t => c325 h _x26 _x23 h1 _x29 t _x42
  have h5 : ¬ p true 1 2 := fun t => c311 h _x27 _x23 t _x29 _x38 _x42
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 2 5 := fun t => c408 h h7 _x1 h3 t _x15 h6
  have h9 : ¬ p false 0 3 := fun t => c152 h t _x1 _x7 _x15 h6 _x16
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : ¬ p true 0 1 := fun t => c275 h _x27 t _x29 h1 h10 _x42
  have h13 : ¬ p true 2 4 := fun t => c6073 h t h12 h11 h10 h4 h5 h2 _x42 _x25 _x39 _x26 h1 _x23 _x38 _x27
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c1299 h h12 h5 h2 h4 _x25 h13 t _x41)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c1300 h h12 h5 h2 h4 _x25 h13 t _x41)
  exact c651 h _x27 _x23 h10 h14 h15 _x39
theorem c6075 (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : ¬ p true 2 6 := fun t => c6068 h t _x7 _x23 _x17 _x6 _x29
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 _x23
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : ¬ p false 5 6 := fun t => c6071 h t h12 h0 _x7 _x23 _x17 _x6 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c323 h h11 _x23 h10 _x29 t h14
  have h16 : ¬ p true 1 6 := fun t => c325 h h6 _x23 h10 _x29 t h14
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : ¬ p false 0 1 := fun t => c6074 h t h14 _x41 _x25 h2 _x7 h4 h6 h7 _x23 h8 h11 _x29
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c6072 h h19 t h14 h12 h2 _x23 _x17 _x6 _x29)
  have h22 : ¬ p true 2 5 := fun t => c275 h h11 h20 _x29 h10 t h14
  have h23 : ¬ p false 2 5 := fun t => c452 h h0 h21 t h17 h18 h12
  exact c14 h h23 h22
theorem c6076 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x25 : ¬ p true 0 4) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 4 5 := fun t => c627 h h3 _x23 h2 h0 t _x41
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c735 h h3 h7 h0 h2 t _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h12 : ¬ p true 1 5 := fun t => c323 h h3 _x23 h2 _x29 t _x42
  have h13 : ¬ p true 1 2 := fun t => c311 h h3 _x23 t _x29 h0 _x42
  have h14 : ¬ p true 1 6 := fun t => c325 h h7 _x23 h2 _x29 t _x42
  have h15 : ¬ p true 3 4 := fun t => c625 h h7 _x23 h2 t _x41 _x42
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1301 h t h13 h12 h14 _x25 h8 h15 h4)
  have h19 : ¬ p false 0 2 := fun t => c460 h h9 t _x15 h17 h16 h5
  have h20 : ¬ p true 2 5 := fun t => c275 h h3 h18 _x29 h2 t _x42
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 1 3 := fun t => c806 h h17 t h11 h5 h21 _x15
  have h23 : ¬ p false 0 1 := fun t => c420 h h9 t h17 _x15 h21 h5
  exact c974 h h23 h19 h6 _x6 h22 h1 _x17 h10
theorem c6077 (_x25 : ¬ p true 0 4) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c6068 h t _x7 _x23 _x17 _x6 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h3 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c6075 h t _x25 _x7 _x23 _x17 _x6 _x29)
  have h11 : ¬ p true 1 4 := fun t => c203 h h8 _x23 h7 _x29 t h10
  have h12 : ¬ p true 4 5 := fun t => c627 h h8 _x23 h7 h5 t h10
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : ¬ p true 5 6 := fun t => c6076 h t h10 _x25 h1 _x23 _x17 _x6 _x29
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c788 h t _x7 h1 h16 h14 h4
  have h18 : ¬ p false 0 1 := fun t => c392 h h9 t _x7 h1 h16 h14
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c974 h h18 t h3 _x6 h17 h6 _x17 h2)
  have h20 : ¬ p false 1 6 := fun t => c440 h h9 h19 _x7 t h16 h14
  have h21 : ¬ p false 1 5 := fun t => c464 h h9 h19 h1 h16 t h13
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  exact c327 h h8 _x23 h7 h5 h23 h22
theorem c6078 (_x31 : p true 1 5) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c6077 h t _x7 _x23 _x17 _x6 _x29)
  have h1 : ¬ p true 2 6 := fun t => c6068 h t _x7 _x23 _x17 _x6 _x29
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 2 3 := fun t => c5792 h t _x29 h8 _x23
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : ¬ p true 1 6 := fun t => c327 h h11 _x23 h10 h8 _x31 t
  have h13 : ¬ p true 4 5 := fun t => c85 h h0 _x23 h10 _x29 _x31 t
  have h14 : ¬ p true 2 5 := fun t => c331 h h11 _x23 t _x31 _x29 h4
  have h15 : ¬ p true 4 6 := fun t => c609 h h6 h0 t h4 _x29 _x31
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h20 : ¬ p false 1 3 := fun t => c788 h t _x7 h2 _x21 h17 h7
  have h21 : ¬ p false 0 4 := fun t => c6071 h _x21 h19 t _x7 _x23 _x17 _x6 _x29
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c969 h t h21 h5 _x6 h20 h9 _x17 h3)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c964 h t h21 h5 _x6 h20 h9 _x17 h3)
  exact c424 h h23 h22 h16 h19 h17 h18
theorem c6079 (_x20 : p false 4 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c416 h _x2 _x1 _x10 _x21 _x20 t
  have h1 : ¬ p false 4 5 := fun t => c412 h _x2 _x1 _x10 t _x20 _x15
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c639 h _x27 _x23 h2 h3 _x38 _x39
theorem c6080 (_x1 : p false 0 1) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 _x23
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c6079 h t _x1 _x2 _x10 _x21 _x15 _x39 _x23 _x38 _x27
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c203 h _x27 _x23 h1 _x29 t h3
  have h5 : ¬ p true 4 5 := fun t => c627 h _x27 _x23 h1 _x38 t h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  exact c400 h _x2 _x1 h6 h7 _x21 _x15
theorem c6081 (_x41 : p true 4 6) (_x2 : p false 0 2) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c6068 h t _x7 _x23 _x17 _x6 _x29
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 1 5 := fun t => c6078 h t _x21 _x7 _x23 _x17 _x6 _x29
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c6080 h t _x2 h7 _x21 h5 h3 _x23 h1 h0 _x29
  have h9 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h11 : ¬ p false 2 3 := fun t => c5792 h t _x29 h1 _x23
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c203 h h0 _x23 h12 _x29 t _x41
  have h14 : ¬ p true 4 5 := fun t => c627 h h0 _x23 h12 h1 t _x41
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : ¬ p false 0 4 := fun t => c464 h t _x2 h5 _x21 h7 h15
  have h18 : ¬ p false 1 3 := fun t => c788 h t _x7 h5 _x21 h16 h10
  exact c969 h h8 h17 h9 _x6 h18 h11 _x17 h2
theorem c6082 (_x2 : p false 0 2) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 5 := fun t => c6078 h t _x21 _x7 _x23 _x17 _x6 _x29
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c6077 h t _x7 _x23 _x17 _x6 _x29)
  have h3 : ¬ p true 2 6 := fun t => c6068 h t _x7 _x23 _x17 _x6 _x29
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p false 2 3 := fun t => c5792 h t _x29 h9 _x23
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : ¬ p false 0 1 := fun t => c6080 h t _x2 h1 _x21 h4 h6 _x23 h9 h12 _x29
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c6081 h t _x2 _x21 _x7 _x23 _x17 _x6 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c6071 h _x21 h16 t _x7 _x23 _x17 _x6 _x29
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c969 h h13 h17 h7 _x6 t h10 _x17 h5)
  have h19 : ¬ p false 2 5 := fun t => c776 h h18 _x7 t _x21 h16 h8
  have h20 : ¬ p false 4 5 := fun t => c788 h h18 _x7 h4 _x21 t h8
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  exact c37 h h2 h14 _x29 h11 h21 h22
theorem c6083 (_x8 : p false 1 3) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x7 : p false 1 2) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c804 h _x10 _x8 _x16 t _x15 _x21
  have h1 : ¬ p false 4 5 := fun t => c788 h _x8 _x7 _x15 _x21 t _x16
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c639 h _x27 _x23 h2 h3 _x38 _x39
theorem c6084 (_x21 : p false 5 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c6068 h t _x7 _x23 _x17 _x6 _x29
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : ¬ p false 2 3 := fun t => c5792 h t _x29 h6 _x23
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : ¬ p true 1 5 := fun t => c6078 h t _x21 _x7 _x23 _x17 _x6 _x29
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c6082 h t _x21 _x7 _x23 _x17 _x6 _x29
  have h13 : ¬ p false 1 3 := fun t => c6083 h t h11 _x21 h1 _x7 h3 h5 _x23 h6 h9
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c964 h h12 t h4 _x6 h13 h7 _x17 h2)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c974 h t h12 h4 _x6 h13 h7 _x17 h2)
  have h16 : ¬ p false 4 6 := fun t => c6071 h _x21 t h14 _x7 _x23 _x17 _x6 _x29
  have h17 : ¬ p false 4 5 := fun t => c392 h h14 h15 _x7 h1 _x21 t
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  exact c627 h h9 _x23 h8 h6 h19 h18
theorem c6085 (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x32 : ¬ p true 1 6) (_x40 : ¬ p true 4 5) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x33 : p true 2 3) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c275 h _x27 t _x29 _x33 _x35 _x42
  have h1 : ¬ p true 3 4 := fun t => c715 h _x27 _x25 t _x33 _x35 _x42
  exact c1297 h h0 _x28 _x31 _x32 _x34 h1 _x40 _x41
theorem c6086 (_x2 : ¬ p false 0 2) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c6077 h t _x7 _x23 _x17 _x6 _x29)
  have h4 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 5 6 := fun t => c6084 h t _x7 _x23 _x17 _x6 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c633 h h3 _x23 h2 h5 h7 t
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p true 2 6 := fun t => c6068 h t _x7 _x23 _x17 _x6 _x29
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c325 h h13 _x23 h2 _x29 t h7
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h18 : ¬ p true 1 5 := fun t => c323 h h17 _x23 h2 _x29 t h7
  have h19 : ¬ p true 1 2 := fun t => c311 h h17 _x23 t _x29 h0 h7
  have h20 : ¬ p true 2 4 := fun t => c709 h h13 h3 t h2 h5 h7
  have h21 : ¬ p true 4 6 := fun t => c629 h h3 _x23 h2 h0 h7 t
  have h22 : ¬ p true 2 5 := fun t => c6085 h t h21 h20 h14 h8 h19 h18 h7 h3 h2 h17 _x29
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h24 : ¬ p false 1 3 := fun t => c806 h h15 t h16 h9 h23 h11
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h21)
  have h26 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h27 : p false 0 1 := Classical.byContradiction (fun t => c6072 h t _x2 h7 h25 h11 _x23 _x17 _x6 _x29)
  have h28 : ¬ p false 0 4 := fun t => c408 h t h27 h26 h23 h11 h25
  exact c964 h _x2 h28 h12 _x6 h24 h1 _x17 h4
theorem c6087 (_x7 : p false 1 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 2 3 := fun t => c5792 h t _x29 h5 _x23
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 2 6 := fun t => c6068 h t _x7 _x23 _x17 _x6 _x29
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c6077 h t _x7 _x23 _x17 _x6 _x29)
  have h12 : ¬ p false 5 6 := fun t => c6084 h t _x7 _x23 _x17 _x6 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c323 h h8 _x23 h7 _x29 t h13
  have h15 : ¬ p true 1 2 := fun t => c311 h h8 _x23 t _x29 h5 h13
  have h16 : ¬ p true 4 5 := fun t => c633 h h11 _x23 h7 h1 h13 t
  have h17 : ¬ p true 1 6 := fun t => c325 h h3 _x23 h7 _x29 t h13
  have h18 : ¬ p true 2 4 := fun t => c709 h h3 h11 t h7 h1 h13
  have h19 : ¬ p true 4 6 := fun t => c629 h h11 _x23 h7 h5 h13 t
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h24 : ¬ p true 2 5 := fun t => c6085 h t h19 h18 h17 h16 h15 h14 h13 h11 h7 h8 _x29
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  have h26 : ¬ p false 1 3 := fun t => c806 h h22 t h4 h21 h25 h10
  have h27 : p false 0 2 := Classical.byContradiction (fun t => c6086 h t _x7 _x23 _x17 _x6 _x29)
  have h28 : ¬ p false 0 4 := fun t => c452 h t h27 h25 h20 h22 h23
  have h29 : ¬ p false 0 1 := fun t => c424 h h27 t h22 h23 h21 h25
  exact c969 h h29 h28 h2 _x6 h26 h6 _x17 h0
theorem c6088 (_x4 : p false 0 4) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c456 h _x4 _x2 _x14 _x21 _x11 t
  have h1 : ¬ p false 4 6 := fun t => c452 h _x4 _x2 _x14 _x10 _x11 t
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c203 h _x27 _x23 _x33 _x29 h2 h3
theorem c6089 (_x2 : p false 0 2) (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 1 2 := fun t => c6087 h t _x23 _x17 _x6 _x29
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c375 h h2 h1 t h6 _x29 h4
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 1 5 := fun t => c315 h h2 _x23 h6 t h9 h4
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p true 2 6 := fun t => c379 h h2 h1 h9 _x29 h6 t
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c5792 h t _x29 h9 _x23
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c381 h h2 h1 h9 h15 h6 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p true 5 6 := fun t => c311 h h2 _x23 h6 _x29 h9 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h21 : ¬ p false 0 1 := fun t => c6080 h t _x2 h11 h19 h13 h4 _x23 h9 h2 _x29
  have h22 : ¬ p false 0 4 := fun t => c6088 h t _x2 h8 h11 h17 h19 h15 _x23 h2 _x29
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c969 h h21 h22 h0 _x6 t h14 _x17 h3)
  have h25 : ¬ p true 4 5 := fun t => c73 h h23 _x23 h6 _x29 h9 t
  have h26 : ¬ p false 4 5 := fun t => c806 h h17 h24 h20 t h8 h13
  exact c19 h h26 h25
theorem c6090 (_x8 : p false 1 3) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x39 : p true 3 6) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c804 h _x10 _x8 _x16 t _x15 _x21
  have h1 : ¬ p false 4 5 := fun t => c806 h _x11 _x8 _x16 t _x14 _x15
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c639 h _x27 _x23 h2 h3 _x38 _x39
theorem c6091 (_x23 : p true 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p false 2 3 := fun t => c5792 h t _x29 h0 _x23
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c5970 h t _x23 _x17 _x6 _x29)
  have h5 : ¬ p false 0 5 := fun t => c6037 h t _x23 _x17 _x6 _x29
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : ¬ p false 3 6 := fun t => c6059 h t _x23 _x17 _x6 _x29
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p false 1 2 := fun t => c6087 h t _x23 _x17 _x6 _x29
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c311 h h1 _x23 h10 _x29 h0 t
  have h12 : ¬ p true 1 6 := fun t => c381 h h1 h6 h0 h3 h10 t
  have h13 : ¬ p true 2 6 := fun t => c379 h h1 h6 h0 _x29 h10 t
  have h14 : ¬ p true 1 5 := fun t => c315 h h1 _x23 h10 t h0 h8
  have h15 : ¬ p true 2 5 := fun t => c375 h h1 h6 t h10 _x29 h8
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h21 : ¬ p false 0 2 := fun t => c6089 h t _x23 _x17 _x6 _x29
  have h22 : ¬ p false 1 3 := fun t => c6090 h t h20 h19 h18 h17 h16 h8 h4 _x23 h0 h1
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c974 h t h21 h5 _x6 h22 h2 _x17 h7)
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c964 h h21 t h5 _x6 h22 h2 _x17 h7)
  have h25 : ¬ p false 4 5 := fun t => c420 h h24 h23 h17 h18 h20 t
  have h26 : ¬ p false 4 6 := fun t => c408 h h24 h23 h19 h20 h18 t
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c19 h h25 t)
  have h28 : p true 4 6 := Classical.byContradiction (fun t => c20 h h26 t)
  exact c627 h h1 _x23 h3 h0 h27 h28
theorem c6092 (_x40 : p true 4 5) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 1 4 := fun t => c619 h _x27 _x26 _x40 t _x29 _x39
  have h2 : ¬ p true 2 4 := fun t => c739 h _x27 _x26 _x40 t _x33 _x39
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h4 : ¬ p false 0 4 := fun t => c464 h t h0 _x15 _x21 _x10 h3
  have h5 : ¬ p false 4 6 := fun t => c404 h h0 _x1 h3 t _x21 _x14
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h8 : ¬ p true 2 6 := fun t => c725 h _x27 h6 _x40 _x38 _x33 t
  have h9 : ¬ p true 1 6 := fun t => c605 h _x27 h6 _x40 _x38 _x29 t
  have h10 : ¬ p true 1 5 := fun t => c603 h _x27 h6 _x40 t _x29 _x39
  have h11 : ¬ p true 2 5 := fun t => c723 h _x27 h6 _x40 t _x33 _x39
  have h12 : ¬ p true 0 1 := fun t => c511 h _x26 t _x29 _x39 h7 _x40
  exact c1193 h h12 h1 h10 h9 _x23 h2 h11 h8
theorem c6093 (_x15 : p false 2 6) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 4 5 := fun t => c6092 h t _x15 _x21 _x26 _x10 h0 _x1 _x14 h1 _x23 h3 _x27 _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c420 h t _x1 _x11 _x15 _x14 h5
  have h7 : ¬ p false 1 4 := fun t => c400 h h2 _x1 t h5 _x21 _x15
  have h8 : ¬ p false 4 6 := fun t => c424 h h2 _x1 _x11 t h5 _x14
  have h9 : ¬ p false 2 4 := fun t => c428 h h2 _x1 _x11 _x21 h5 t
  exact c1615 h _x8 _x12 _x17 _x18 h6 h7 h9 h8
theorem c6094 (_x19 : p false 4 5) (_x7 : p false 1 2) (_x36 : p true 2 6) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x38 : p true 3 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c440 h t _x2 _x7 _x11 _x21 _x19
  have h1 : ¬ p false 2 4 := fun t => c428 h _x2 _x1 _x11 _x21 _x19 t
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c713 h _x26 h2 h3 _x36 _x39 _x38
theorem c6095 (_x11 : p false 1 6) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 2 6 := fun t => c6093 h t _x11 _x21 _x8 _x26 _x10 _x18 _x1 _x14 _x12 _x23 _x17 _x27 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 1 2 := fun t => c379 h _x27 _x26 h3 _x29 t h5
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c6094 h t h7 h5 _x11 _x21 _x26 h0 _x1 h2 h3
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c619 h _x27 _x26 h9 t _x29 h0
  have h11 : ¬ p true 0 4 := fun t => c725 h _x27 t h9 h3 h1 h5
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  exact c456 h h13 h2 _x14 _x21 _x11 h12
theorem c6097 (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c388 h _x4 _x1 _x7 _x14 _x21 t
  have h1 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  exact c1731 h h1 _x8 _x12 _x17 _x6 _x11 _x15 h0
theorem c6098 (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 1 2 := fun t => c381 h h0 _x26 h2 h1 t h3
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 0 4 := fun t => c6097 h t _x15 h5 _x11 _x21 _x8 _x1 _x14 _x12 _x2 _x17 _x6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c713 h _x26 h8 t h6 _x39 h2
  have h10 : ¬ p true 4 6 := fun t => c727 h _x26 h8 t h6 h1 h2
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  exact c416 h _x2 _x1 _x10 _x21 h12 h11
theorem c6099 (_x21 : p false 5 6) (_x8 : ¬ p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 1 6 := fun t => c6095 h t _x21 _x8 _x26 _x10 _x18 _x1 _x14 _x12 h2 _x17 h5 _x29
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c6098 h t h6 _x21 _x8 _x26 _x10 h0 _x1 _x14 _x12 h3 _x17 _x6)
  have h8 : ¬ p true 4 5 := fun t => c6092 h t h7 _x21 _x26 _x10 h0 _x1 _x14 h1 h2 h4 h5 _x29
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c400 h h3 _x1 t h9 _x21 h7
  have h11 : ¬ p false 4 6 := fun t => c412 h h3 _x1 _x10 h9 t h7
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  exact c615 h h5 _x26 h4 _x29 h12 h13
theorem c6100 (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c1714 h _x8 _x12 t _x17 _x6 _x11 _x20 _x21)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c1729 h t _x8 _x12 _x17 _x6 _x11 _x20 _x21)
  have h7 : ¬ p true 1 4 := fun t => c615 h h3 _x26 h2 _x29 t h4
  have h8 : ¬ p false 1 4 := fun t => c100 h h6 h1 _x14 _x10 t h5
  exact c9 h h8 h7
theorem c6101 (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c6100 h t _x11 _x21 _x8 _x26 _x10 _x14 _x12 _x17 _x6 _x29)
  have h6 : ¬ p false 0 4 := fun t => c408 h t _x1 _x10 _x14 _x15 h5
  have h7 : ¬ p false 4 5 := fun t => c412 h h1 _x1 _x10 t h5 _x15
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  exact c605 h h3 h8 h9 h2 _x29 h4
theorem c6102 (_x20 : p false 4 6) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p false 0 4 := fun t => c452 h t h0 _x14 _x10 _x11 _x20
  have h2 : ¬ p false 4 5 := fun t => c412 h h0 _x1 _x10 t _x20 _x15
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h5 : ¬ p true 1 5 := fun t => c603 h _x27 h3 h4 t _x29 _x39
  have h6 : ¬ p true 2 5 := fun t => c723 h _x27 h3 h4 t _x33 _x39
  have h7 : ¬ p true 2 4 := fun t => c709 h _x26 h3 t _x33 _x39 _x42
  have h8 : ¬ p true 1 4 := fun t => c587 h _x27 h3 t _x29 _x38 _x42
  have h9 : ¬ p true 2 6 := fun t => c725 h _x27 h3 h4 _x38 _x33 t
  have h10 : ¬ p true 1 6 := fun t => c605 h _x27 h3 h4 _x38 _x29 t
  have h11 : ¬ p true 0 1 := fun t => c513 h h3 t _x29 _x39 _x42 h4
  exact c1193 h h11 h8 h5 h10 _x23 h7 h6 h9
theorem c6103 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c615 h _x27 _x26 _x38 _x29 t _x41
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c735 h _x27 _x26 _x38 _x33 t _x41
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 0 1 := fun t => c511 h _x26 t _x29 _x39 _x41 _x40
  have h5 : ¬ p true 3 4 := fun t => c2326 h _x33 t _x38 _x39 _x40 _x41 _x42
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c220 h t h3 _x15 _x11 h1 h6
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c555 h _x27 h8 _x29 t _x40 _x41
  have h10 : ¬ p true 2 6 := fun t => c679 h _x26 h8 _x33 t _x41 _x40
  have h11 : ¬ p true 1 6 := fun t => c559 h _x26 h8 _x29 t _x41 _x40
  have h12 : ¬ p true 2 5 := fun t => c675 h _x27 h8 _x33 t _x40 _x41
  exact c1193 h h4 h0 h9 h11 _x23 h2 h12 h10
theorem c6104 (_x11 : p false 1 6) (_x15 : p false 2 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c6102 h t _x11 _x15 _x42 _x26 _x10 _x39 _x1 _x14 _x33 _x23 _x38 _x27 _x29
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : ¬ p true 1 4 := fun t => c615 h _x27 _x26 _x38 _x29 t h1
  have h3 : ¬ p true 2 4 := fun t => c735 h _x27 _x26 _x38 _x33 t h1
  have h4 : ¬ p true 4 5 := fun t => c6103 h t h1 _x11 _x15 _x42 _x26 _x39 _x33 _x23 _x38 _x27 _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c420 h t _x1 _x11 _x15 _x14 h5
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 1 5 := fun t => c609 h _x26 h7 h1 _x39 _x29 t
  have h9 : ¬ p true 2 5 := fun t => c729 h _x26 h7 h1 _x39 _x33 t
  have h10 : ¬ p true 1 6 := fun t => c607 h _x26 h7 h1 t _x29 _x38
  have h11 : ¬ p true 2 6 := fun t => c727 h _x26 h7 h1 t _x33 _x38
  have h12 : ¬ p true 0 1 := fun t => c509 h h7 t _x29 _x38 _x42 h1
  exact c1193 h h12 h2 h8 h10 _x23 h3 h9 h11
theorem c6105 (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c6101 h t _x15 _x21 _x8 _x26 _x10 _x1 _x14 _x12 _x17 _x6 _x29)
  exact c6104 h h5 _x15 _x29 h0 _x26 _x10 _x39 _x1 _x14 h1 h2 h3 h4
theorem c6106 (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c1728 h t _x8 _x12 _x17 _x6 _x15 _x20 _x21)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c1713 h _x8 _x12 t _x17 _x6 _x15 _x20 _x21)
  have h7 : ¬ p true 1 4 := fun t => c615 h h3 _x26 h2 _x29 t h4
  have h8 : ¬ p false 1 4 := fun t => c100 h h5 h1 _x14 _x10 t h6
  exact c9 h h8 h7
theorem c6107 (_x11 : p false 1 6) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c452 h t _x2 _x14 _x10 _x11 _x20
  have h1 : ¬ p false 4 5 := fun t => c424 h _x2 _x1 _x11 _x20 t _x14
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c725 h _x27 h2 h3 _x38 _x33 _x36
theorem c6108 (_x8 : ¬ p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 5 6 := fun t => c6099 h t _x8 _x26 _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h7 : ¬ p false 2 6 := fun t => c6105 h t h6 _x8 _x26 _x10 h0 _x1 _x14 _x12 _x17 _x6 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c379 h h5 _x26 h4 _x29 t h8
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c6106 h t h7 h6 _x8 _x26 _x10 _x14 _x12 _x17 _x6 _x29)
  have h12 : ¬ p false 1 6 := fun t => c6107 h t h11 h8 _x10 _x1 _x14 h1 h3 h4 h5
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c1715 h _x8 _x12 t _x17 _x6 h12 h7 h6)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c1730 h t _x8 _x12 _x17 _x6 h12 h7 h6)
  have h15 : ¬ p false 1 4 := fun t => c100 h h14 h3 _x14 _x10 t h13
  have h16 : ¬ p false 2 4 := fun t => c60 h h14 _x1 _x10 _x14 t h13
  have h17 : ¬ p false 4 5 := fun t => c32 h h14 _x1 h10 _x14 t h13
  have h18 : ¬ p false 0 4 := fun t => c4881 h t h14 _x1 h3
  exact c1616 h _x8 _x12 _x17 _x18 h18 h15 h16 h17
theorem c6109 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c725 h _x27 t _x40 _x38 _x33 _x36
  have h1 : ¬ p true 3 4 := fun t => c741 h _x27 _x26 _x40 t _x33 _x36
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  exact c98 h h2 _x2 _x14 _x10 _x8 h3
theorem c6110 (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 4 5 := fun t => c6109 h t h4 _x8 _x26 _x10 _x14 h1 _x2 h2 h3
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 _x8 t h6 _x14
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c737 h h3 _x26 h2 h8 t h4
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p true 0 4 := fun t => c717 h _x26 t h8 h1 h4 h0
  have h12 : ¬ p false 0 3 := fun t => c96 h t _x2 h10 h6 _x10 _x8
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1720 h h12 _x12 h7 _x17 _x6 t _x15 _x21)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c1718 h h12 _x12 h7 _x17 _x6 _x15 t _x21)
  exact c452 h h13 _x2 _x14 _x10 h14 h15
theorem c6112 (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c6110 h t _x21 _x8 _x26 _x10 _x1 _x14 _x12 h2 _x17 _x6)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : ¬ p false 3 4 := fun t => c40 h h2 _x1 _x8 t _x19 _x14
  have h6 : ¬ p false 4 6 := fun t => c412 h h2 _x1 _x10 _x19 t h3
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c1719 h t _x12 h5 _x17 _x6 _x11 h6 _x21)
  have h9 : ¬ p true 0 4 := fun t => c597 h _x26 t h7 _x29 h0 h4
  have h10 : ¬ p false 0 4 := fun t => c4881 h t h8 _x1 h2
  exact c4 h h10 h9
theorem c6113 (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c6110 h t _x21 _x8 _x26 _x10 _x1 _x14 _x12 h2 _x17 _x6)
  have h7 : ¬ p false 1 6 := fun t => c6104 h t h6 _x29 h5 _x26 _x10 _x39 _x1 _x14 h0 h1 h3 h4
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 4 5 := fun t => c6112 h t h7 _x21 _x8 _x26 _x10 _x1 _x14 _x12 _x17 _x6 _x29
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c605 h h4 t h10 h3 _x29 h8
  have h12 : ¬ p true 3 4 := fun t => c621 h h4 _x26 h10 t _x29 h8
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  exact c98 h h13 h2 _x14 _x10 _x8 h14
theorem c6114 (_x15 : p false 2 6) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 4 5 := fun t => c6092 h t _x15 _x21 _x26 _x10 _x39 _x1 _x14 _x33 _x23 _x38 _x27 _x29
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p false 1 4 := fun t => c400 h h0 _x1 t h2 _x21 _x15
  have h4 : ¬ p false 4 6 := fun t => c412 h h0 _x1 _x10 h2 t _x15
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  exact c615 h _x27 _x26 _x38 _x29 h5 h6
theorem c6115 (_x26 : p true 0 5) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c6108 h t _x26 _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c6113 h t h6 _x26 _x10 h0 _x1 _x14 _x12 _x17 _x6 _x29)
  have h8 : ¬ p false 2 6 := fun t => c6114 h t h7 _x26 _x10 h0 _x1 _x14 h1 h2 h4 h5 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c379 h h5 _x26 h4 _x29 t h9
  have h11 : ¬ p true 4 5 := fun t => c6109 h t h9 h6 _x26 _x10 _x14 h1 h3 h4 h5
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h14 : ¬ p false 3 4 := fun t => c40 h h3 _x1 h6 t h13 _x14
  have h15 : ¬ p false 1 6 := fun t => c6094 h h13 h12 h9 t h7 _x26 h0 _x1 h3 h4
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : ¬ p true 2 4 := fun t => c737 h h5 _x26 h4 h16 t h9
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c416 h h3 _x1 _x10 h7 t h18
  have h20 : ¬ p false 0 3 := fun t => c96 h t h3 h18 h13 _x10 h6
  exact c1721 h h20 _x12 h14 _x17 _x6 h15 h8 h19
theorem c6116 (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 _x8 t _x19 _x14
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c1721 h t _x12 h0 _x17 _x6 _x11 _x15 _x20)
  have h2 : ¬ p false 0 4 := fun t => c4881 h t h1 _x1 _x2
  have h3 : ¬ p false 1 4 := fun t => c104 h h1 _x2 _x14 _x19 t _x8
  have h4 : ¬ p false 2 4 := fun t => c96 h h1 _x2 t _x19 _x10 _x8
  exact c1836 h h2 h3 h4 h0 _x6 _x11 _x15 _x18
theorem c6117 (_x20 : ¬ p false 4 6) (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c40 h h1 _x1 _x8 t _x19 _x14
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c6116 h t _x20 _x19 _x8 _x15 _x10 _x18 _x1 _x14 _x12 h1 _x17 _x6)
  have h11 : ¬ p false 0 3 := fun t => c336 h t h1 _x14 _x21 h10 _x8
  have h12 : ¬ p false 2 4 := fun t => c428 h h1 _x1 h10 _x21 _x19 t
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : ¬ p true 1 2 := fun t => c227 h h8 h13 _x29 t h14 h9
  have h16 : ¬ p true 1 4 := fun t => c231 h h8 h13 _x29 t h14 h4
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h18 : ¬ p false 0 4 := fun t => c440 h t h1 h17 h10 _x21 _x19
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c707 h h8 h19 h14 h6 h7 t
  have h21 : ¬ p true 1 6 := fun t => c257 h h8 h19 h14 h6 _x29 t
  exact c5803 h h4 h5 _x40 h20 h14 h16 h21 h19 h3 h8 _x29 h7
theorem c6118 (_x20 : p false 4 6) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 2 4 := fun t => c416 h h2 _x1 _x10 _x21 _x20 t
  have h6 : ¬ p false 1 4 := fun t => c404 h h2 _x1 t _x20 _x21 _x14
  have h7 : ¬ p false 1 6 := fun t => c6107 h t _x20 h0 _x10 _x1 _x14 _x33 h2 h3 h4
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c1836 h t h6 h5 _x16 _x6 h7 _x15 _x18)
  have h11 : ¬ p false 0 3 := fun t => c4853 h h8 h10 t h2 _x1
  have h12 : ¬ p true 0 3 := fun t => c231 h h4 t _x29 h9 h8 h0
  exact c3 h h11 h12
theorem c6119 (_x21 : p false 5 6) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c40 h h1 _x1 _x8 t _x19 _x14
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 4 6 := fun t => c6118 h t _x21 h2 _x15 _x10 _x18 _x1 _x14 h4 _x17 _x6 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c6116 h t h7 _x19 _x8 _x15 _x10 _x18 _x1 _x14 _x12 h1 _x17 _x6)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c6117 h h7 t _x21 _x19 _x8 _x15 _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h10 : ¬ p false 0 3 := fun t => c336 h t h1 _x14 _x21 h8 _x8
  have h11 : ¬ p false 2 4 := fun t => c428 h h1 _x1 h8 _x21 _x19 t
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  exact c695 h h6 h12 h5 h9 h13 h3
theorem c6120 (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 _x8 t _x19 _x14
  have h1 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 _x2
  have h2 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 _x14 _x19 t _x8
  have h3 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t _x19 _x10 _x8
  exact c1833 h h1 h2 h3 h0 _x6 _x15 _x18 _x21
theorem c6121 (_x19 : p false 4 5) (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 3 4 := fun t => c40 h h3 _x1 _x8 t _x19 _x14
  have h7 : ¬ p false 5 6 := fun t => c6119 h t _x19 _x8 _x15 _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h8 : ¬ p false 0 3 := fun t => c6120 h t h7 _x19 _x8 _x15 _x10 _x18 _x1 _x14 h3 _x6
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c1720 h h8 _x12 h6 _x17 _x6 t _x15 h7)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c1718 h h8 _x12 h6 _x17 _x6 _x15 t h7)
  exact c6107 h h9 h10 h0 _x10 _x1 _x14 h1 h3 h4 h5
theorem c6122 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 5 6 := fun t => c416 h _x2 _x1 _x10 t _x20 _x13
  have h5 : ¬ p false 1 6 := fun t => c6107 h t _x20 h0 _x10 _x1 _x14 h1 _x2 h2 h3
  exact c1720 h _x3 _x12 _x16 _x17 _x6 h5 _x15 h4
theorem c6123 (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 4 5 := fun t => c6121 h t _x8 _x15 _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c725 h h5 t h7 h4 h1 h0
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c4881 h h9 t _x1 h3
  have h11 : ¬ p false 3 4 := fun t => c98 h h9 h3 _x14 _x10 _x8 t
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : ¬ p true 2 4 := fun t => c695 h h5 h12 h4 h7 t h0
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c6122 h t h14 h11 h10 _x15 _x10 _x1 _x14 _x12 h3 _x17 _x6
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1718 h h10 _x12 h11 _x17 _x6 _x15 h15 t)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c1721 h h10 _x12 h11 _x17 _x6 t _x15 h15)
  exact c426 h h9 _x1 h17 h16 _x14 h14
theorem c6124 (_x13 : p false 2 4) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 _x11 _x21 t _x13
  have h1 : ¬ p false 0 4 := fun t => c426 h t _x1 _x11 _x21 _x14 _x13
  have h2 : ¬ p false 1 4 := fun t => c444 h _x5 _x2 _x13 t _x11 _x21
  exact c1614 h _x8 _x12 _x17 _x18 h1 h2 h0 _x20
theorem c6125 (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x15 : ¬ p false 2 6) (_x26 : ¬ p true 0 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c1728 h _x3 _x8 _x12 _x17 _x6 _x15 _x20 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c1731 h _x3 _x8 _x12 _x17 _x6 t _x15 _x20)
  have h11 : ¬ p false 2 4 := fun t => c6124 h t h10 h9 _x20 _x8 h2 _x18 _x1 _x14 _x12 h5 _x17
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c695 h h7 h8 h6 t h12 h1
  have h14 : ¬ p true 1 2 := fun t => c227 h h7 h8 _x29 t h12 h0
  have h15 : ¬ p true 2 5 := fun t => c691 h h7 h8 h6 t h12 h0
  have h16 : ¬ p true 1 4 := fun t => c231 h h7 h8 _x29 t h12 h1
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h14)
  have h19 : ¬ p false 0 4 := fun t => c440 h t h5 h18 h10 h9 h17
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c707 h h7 h20 h12 h3 h6 t
  have h22 : ¬ p true 1 6 := fun t => c257 h h7 h20 h12 h3 _x29 t
  have h23 : ¬ p true 0 1 := fun t => c155 h h7 t _x29 h3 h12 h0
  exact c1349 h h23 h14 h16 h22 _x26 h15 h13 h21
theorem c6126 (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 3 := fun t => c6123 h t _x15 _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p true 0 5 := fun t => c6115 h t _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c6125 h t _x20 h0 _x15 h2 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h11 : ¬ p false 0 4 := fun t => c4881 h t h10 _x1 h7
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c725 h h9 h12 t h8 h5 h1
  have h14 : ¬ p true 1 4 := fun t => c253 h h9 h12 t _x29 h5 h1
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c100 h h10 h7 _x14 _x10 h15 t
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1716 h h0 _x12 h16 _x17 _x6 t _x15 _x20)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1713 h h0 _x12 h16 _x17 _x6 _x15 _x20 t)
  have h20 : ¬ p false 2 4 := fun t => c6124 h t h18 h19 _x20 h0 h3 _x18 _x1 _x14 _x12 h7 _x17
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 5 6 := fun t => c707 h h9 h12 h21 h5 h8 t
  have h23 : ¬ p true 1 6 := fun t => c257 h h9 h12 h21 h5 _x29 t
  exact c5803 h h1 h4 h13 h22 h21 h14 h23 h12 h17 h9 _x29 h8
theorem c6127 (_x3 : p false 0 3) (_x20 : p false 4 6) (_x8 : ¬ p false 1 3) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 1 6 := fun t => c6107 h t _x20 h5 _x10 _x1 _x14 h4 h3 h1 h0
  have h7 : ¬ p false 0 4 := fun t => c4881 h t _x3 _x1 h3
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 1 4 := fun t => c253 h h0 h8 t _x29 h4 h5
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c404 h h3 _x1 h10 _x20 t _x14
  have h12 : ¬ p false 3 4 := fun t => c100 h _x3 h3 _x14 _x10 h10 t
  exact c1715 h _x8 _x12 h12 _x17 _x6 h6 _x15 h11
theorem c6128 (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 1 3 := fun t => c6123 h t _x15 _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c6126 h t _x15 _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h8 : ¬ p false 1 6 := fun t => c6107 h t h7 h5 _x10 _x1 _x14 h0 h2 h3 h4
  have h9 : ¬ p false 0 3 := fun t => c6127 h t h7 h6 _x15 _x10 _x1 _x14 _x12 _x17 _x6 _x29
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c1730 h h9 h6 _x12 _x17 _x6 h8 _x15 t)
  have h12 : ¬ p false 2 4 := fun t => c416 h h2 _x1 _x10 h11 h7 t
  have h13 : ¬ p false 1 4 := fun t => c404 h h2 _x1 t h7 h11 _x14
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  exact c231 h h4 h10 _x29 h15 h14 h5
theorem c6129 (_x20 : p false 4 6) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p false 1 4 := fun t => c462 h _x5 _x2 _x15 _x20 t _x10
  have h2 : ¬ p false 0 4 := fun t => c408 h t _x1 _x10 _x14 _x15 _x20
  have h3 : ¬ p false 4 5 := fun t => c412 h _x2 _x1 _x10 t _x20 _x15
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c1616 h _x8 _x12 _x17 _x18 h2 h1 t h3)
  have h7 : ¬ p true 5 6 := fun t => c587 h _x27 h5 h4 _x29 h0 t
  have h8 : ¬ p false 5 6 := fun t => c416 h _x2 _x1 _x10 t _x20 h6
  exact c21 h h8 h7
theorem c6130 (_x30 : p true 1 4) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 0 4 := fun t => c587 h h5 t _x30 _x29 h4 h0
  have h7 : ¬ p true 4 5 := fun t => c2371 h _x30 h5 h4 _x39 t h1 h0
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : ¬ p false 1 6 := fun t => c420 h h8 _x1 t _x15 _x14 h9
  have h11 : ¬ p false 0 3 := fun t => c4881 h h8 t _x1 h3
  exact c1729 h h11 _x8 _x12 _x17 _x6 h10 _x20 _x21
theorem c6131 (_x4 : p false 0 4) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : ¬ p false 1 6 := fun t => c472 h _x5 _x4 _x9 t _x15 _x14
  exact c1729 h h0 _x8 _x12 _x17 _x6 h1 _x20 _x21
theorem c6132 (_x3 : ¬ p false 0 3) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 0 1 := fun t => c509 h _x25 t _x29 h2 h0 h1
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 2 4 := fun t => c707 h h5 _x25 t h4 h2 h0
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c1729 h _x3 _x8 _x12 _x17 _x6 t _x20 _x21)
  have h12 : ¬ p true 2 5 := fun t => c677 h _x25 h10 h4 t h0 h1
  have h13 : ¬ p true 1 5 := fun t => c557 h _x25 h10 _x29 t h0 h1
  have h14 : ¬ p false 4 5 := fun t => c458 h _x5 h9 _x15 h11 h7 t
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c725 h h5 _x25 h15 h2 h4 t
  have h17 : ¬ p true 1 6 := fun t => c605 h h5 _x25 h15 h2 _x29 t
  exact c1193 h h3 _x30 h13 h17 h8 h6 h12 h16
theorem c6133 (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h6 : ¬ p true 1 4 := fun t => c6130 h t _x21 _x20 _x8 _x15 _x39 _x1 _x14 _x12 _x17 _x6 _x29
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c6131 h t h7 _x21 _x20 _x8 _x15 _x5 _x1 _x14 _x12 h2 _x17 _x6
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c707 h h4 h9 t h0 h3 h5
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c6132 h t h9 h6 _x21 _x20 _x8 _x15 _x5 _x12 _x17 _x6 _x29)
  have h13 : ¬ p false 3 4 := fun t => c60 h h12 _x1 _x10 _x14 h11 t
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c1714 h _x8 _x12 h13 _x17 _x6 t _x20 _x21)
  exact c5823 h _x1 _x5 _x14 _x15 h11 h7 h12 h15 h14 h3
theorem c6134 (_x9 : p false 1 4) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c400 h _x2 _x1 _x9 t _x21 _x15
  have h1 : ¬ p false 0 4 := fun t => c464 h t _x2 _x15 _x21 _x10 _x9
  have h2 : ¬ p false 2 4 := fun t => c396 h _x5 _x1 _x9 t _x15 _x21
  exact c1613 h _x8 _x12 _x17 _x18 h1 h2 h0 _x20
theorem c6135 (_x4 : ¬ p false 0 4) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x26 : ¬ p true 0 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c1615 h _x8 _x12 _x17 _x18 _x4 _x9 t _x20)
  have h8 : ¬ p true 2 6 := fun t => c253 h _x27 h6 h0 _x29 h3 t
  have h9 : ¬ p true 1 5 := fun t => c591 h _x27 h6 h0 t h5 h2
  have h10 : ¬ p true 5 6 := fun t => c587 h _x27 h6 h0 _x29 h5 t
  have h11 : ¬ p true 1 2 := fun t => c251 h _x27 h6 h0 t h3 h2
  have h12 : ¬ p false 1 6 := fun t => c6124 h h7 t _x21 _x20 _x8 h1 _x18 _x1 _x14 _x12 h4 _x17
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c605 h _x27 h6 t h5 _x29 h13
  have h15 : ¬ p true 2 4 := fun t => c257 h _x27 h6 t h3 _x29 h13
  exact c1549 h _x23 h11 h15 h8 _x26 h9 h14 h10
theorem c6136 (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c6128 h t _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h1 : ¬ p true 0 5 := fun t => c6115 h t _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 4 6 := fun t => c6129 h t _x8 h0 h2 _x10 _x18 _x1 _x14 _x12 h5 _x17 h6 _x29
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c6133 h t h7 _x8 h0 h2 _x10 h3 _x1 _x14 _x12 _x17 _x6 _x29)
  have h10 : ¬ p false 1 4 := fun t => c6134 h t h9 h7 _x8 h0 h2 _x10 _x18 _x1 _x12 h5 _x17
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c6135 h t h10 h9 h7 _x8 h1 _x18 _x1 _x14 _x12 h4 _x17 h6 _x29)
  have h12 : ¬ p false 2 4 := fun t => c414 h h11 _x1 _x10 h9 h0 t
  have h13 : ¬ p false 0 3 := fun t => c4881 h h11 t _x1 h5
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c1617 h h13 _x12 _x17 _x18 h10 h12 t h7)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h17 : ¬ p true 1 2 := fun t => c227 h h6 h16 _x29 t h14 h8
  have h18 : ¬ p false 1 2 := fun t => c392 h h11 _x1 t h0 h9 h15
  exact c7 h h18 h17
theorem c6137 (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p false 1 4 := fun t => c464 h _x4 _x2 _x15 _x21 _x10 t
  have h4 : ¬ p false 2 4 := fun t => c414 h _x4 _x1 _x10 _x21 _x15 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c1617 h _x3 _x12 _x17 _x18 h3 h4 t _x20)
  have h7 : ¬ p true 1 2 := fun t => c235 h _x27 h0 h2 t h5 h1
  have h8 : ¬ p false 1 2 := fun t => c392 h _x4 _x1 t _x15 _x21 h6
  exact c7 h h8 h7
theorem c6138 (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x15 : p false 2 6) (_x26 : ¬ p true 0 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c1620 h _x3 _x12 _x17 _x18 _x4 _x9 t _x20)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c1619 h _x3 _x12 _x17 _x18 _x4 _x9 t _x20)
  have h9 : ¬ p true 1 5 := fun t => c571 h _x27 h1 h5 t h6 h2
  have h10 : ¬ p true 1 2 := fun t => c235 h _x27 h1 h4 t h6 h2
  have h11 : ¬ p true 2 6 := fun t => c253 h _x27 h0 h6 _x29 h4 t
  have h12 : ¬ p true 5 6 := fun t => c587 h _x27 h0 h6 _x29 h5 t
  have h13 : ¬ p false 1 6 := fun t => c418 h h3 _x1 t _x15 h7 h8
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c605 h _x27 h0 t h5 _x29 h14
  have h16 : ¬ p true 2 4 := fun t => c257 h _x27 h0 t h4 _x29 h14
  exact c1549 h _x23 h10 h16 h11 _x26 h9 h15 h12
theorem c6139 (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x26 : ¬ p true 0 5) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 0 3 := fun t => c344 h t h1 _x15 _x21 _x10 _x8
  have h3 : ¬ p false 0 4 := fun t => c6137 h t h2 _x21 _x20 _x15 _x10 _x18 _x1 _x12 h1 _x17 _x27
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c6138 h t h3 h2 _x20 _x15 _x26 _x18 _x1 _x12 _x23 _x17 _x27 _x29)
  have h5 : ¬ p false 4 5 := fun t => c400 h h1 _x1 h4 t _x21 _x15
  have h6 : ¬ p false 2 4 := fun t => c396 h h0 _x1 h4 t _x15 _x21
  exact c1618 h h2 _x12 _x17 _x18 h3 h6 h5 _x20
theorem c6140 (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x5 : p false 0 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p true 1 4 := fun t => c587 h h6 _x25 t _x29 h5 h0
  have h8 : ¬ p true 2 4 := fun t => c707 h h6 _x25 t h2 h5 h0
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : ¬ p false 3 4 := fun t => c38 h _x5 _x1 _x8 t h10 _x14
  have h12 : ¬ p false 0 3 := fun t => c110 h _x5 t _x8 h9 h10 _x14
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1719 h h12 _x12 h11 _x17 _x6 t _x20 _x21)
  have h15 : ¬ p true 4 5 := fun t => c2232 h h7 h13 h5 _x39 t h1 h0
  have h16 : ¬ p false 4 5 := fun t => c458 h _x5 h4 _x15 h14 h9 t
  exact c19 h h16 h15
theorem c6141 (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c6136 h t _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c6128 h t _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h2 : ¬ p true 0 5 := fun t => c6115 h t _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : ¬ p false 5 6 := fun t => c6139 h t _x20 h0 h1 h2 _x10 _x18 _x1 _x12 h6 _x17 h9 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c6140 h t h11 _x20 h0 h1 h3 h4 _x1 _x14 _x12 _x17 _x6 _x29
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 0 3 := fun t => c4881 h h14 t _x1 h7
  have h16 : ¬ p false 3 4 := fun t => c98 h h14 h7 _x14 _x10 h0 t
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1719 h h15 _x12 h16 _x17 _x6 t _x20 h11)
  have h19 : ¬ p true 4 5 := fun t => c2326 h h5 h17 h8 h4 t h10 h12
  have h20 : ¬ p false 4 5 := fun t => c420 h h14 _x1 h18 h1 _x14 t
  exact c19 h h20 h19
theorem c6142 (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 0 5 := fun t => c6115 h t _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c6128 h t _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c6136 h t _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c6141 h t _x10 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h11 : ¬ p false 1 4 := fun t => c462 h h7 h3 h8 h10 t _x10
  have h12 : ¬ p false 0 4 := fun t => c408 h t _x1 _x10 _x14 h8 h10
  have h13 : ¬ p false 4 5 := fun t => c412 h h3 _x1 _x10 t h10 h8
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h16 : ¬ p true 1 2 := fun t => c251 h h5 h15 h14 t h1 h0
  have h17 : ¬ p true 5 6 := fun t => c587 h h5 h15 h14 _x29 h4 t
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : ¬ p false 2 4 := fun t => c384 h h7 _x1 h18 t h10 h19
  have h21 : ¬ p false 0 3 := fun t => c348 h h7 t h9 h18 h8 h19
  exact c1621 h h21 _x12 _x17 _x18 h12 h11 h20 h13
theorem c6143 (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t _x20 _x21 _x14
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c591 h _x27 t h5 h1 h3 _x39
  have h7 : ¬ p true 0 5 := fun t => c613 h _x27 t h1 h5 h0 _x39
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h10 : ¬ p false 0 3 := fun t => c4881 h h8 t _x1 _x2
  have h11 : ¬ p false 1 2 := fun t => c388 h h8 _x1 t _x14 _x21 _x20
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1216 h h11 h4 _x10 t h10 _x12 _x16 _x17)
  have h15 : ¬ p true 4 6 := fun t => c571 h _x27 h12 h3 h1 h5 t
  have h16 : ¬ p true 5 6 := fun t => c563 h _x27 h12 h0 h5 h1 t
  have h17 : ¬ p true 2 6 := fun t => c243 h _x27 h12 h0 h5 h13 t
  have h18 : ¬ p false 4 5 := fun t => c424 h _x2 _x1 h14 _x20 t _x14
  have h19 : ¬ p false 2 4 := fun t => c422 h h9 _x1 h14 _x20 t _x14
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : ¬ p true 1 6 := fun t => c759 h t h13 h21 h20 h3 _x39
  exact c3847 h h12 h3 h17 h1 h20 h21 h22 h2 h5 h15 h16 h13
theorem c6144 (_x20 : p false 4 6) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p false 3 4 := fun t => c160 h h3 _x1 _x8 t _x20 _x15
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 5 6 := fun t => c6143 h t h4 _x20 _x10 h1 _x1 _x14 _x12 h3 _x17 _x27
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c595 h _x27 t h5 _x29 h0 h7
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c4881 h h9 t _x1 h3
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c563 h _x27 h11 h5 t h0 h7
  have h13 : ¬ p true 1 2 := fun t => c355 h _x27 h11 h2 t h0 h7
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : ¬ p false 0 5 := fun t => c402 h t _x1 h14 _x20 _x15 _x14
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1669 h h10 _x12 h4 _x18 h15 _x10 t h6)
  have h18 : ¬ p true 2 6 := fun t => c373 h _x27 h16 h0 _x29 h2 t
  have h19 : ¬ p true 4 6 := fun t => c611 h _x27 h16 h0 _x29 h5 t
  have h20 : ¬ p false 1 6 := fun t => c420 h h9 _x1 t _x15 _x14 h17
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 2 5 := fun t => c377 h _x27 h16 t h2 _x29 h21
  have h23 : ¬ p true 4 5 := fun t => c621 h _x27 h16 t h5 _x29 h21
  exact c1499 h _x23 h13 h22 h18 h8 h12 h23 h19
theorem c6145 (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 h5
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c355 h h6 h8 h3 t h2 h0
  have h10 : ¬ p true 4 5 := fun t => c555 h h6 h8 _x29 h2 t h1
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : ¬ p false 3 4 := fun t => c2364 h _x8 _x10 _x4 _x14 _x15 h5 h11 _x1 t
  have h14 : ¬ p false 1 6 := fun t => c420 h _x4 _x1 t _x15 _x14 h12
  exact c1719 h h7 _x12 h13 _x17 _x6 h14 _x20 _x21
theorem c6146 (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : ¬ p false 1 5 := fun t => c6142 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h3 : ¬ p false 4 6 := fun t => c6144 h t _x8 _x15 h2 _x18 _x1 _x14 _x12 h1 _x17 h0 _x29
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : ¬ p false 0 4 := fun t => c6145 h t _x21 h3 _x8 _x15 h2 _x1 _x14 _x12 _x17 _x6 _x29
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c609 h t h8 h4 h6 _x29 h5
  have h10 : ¬ p false 0 5 := fun t => c6140 h h8 _x21 h3 _x8 _x15 t h6 _x1 _x14 _x12 _x17 _x6 _x29
  exact c5 h h10 h9
theorem c6147 (_x25 : p true 0 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c591 h _x27 _x25 t _x31 _x38 _x39
  have h1 : ¬ p true 4 5 := fun t => c603 h _x27 _x25 t _x31 _x29 _x39
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  exact c400 h _x2 _x1 h2 h3 _x21 _x15
theorem c6148 (_x8 : p false 1 3) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c6142 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 4 6 := fun t => c6144 h t _x8 _x15 h0 _x18 _x1 _x14 _x12 h3 _x17 h6 _x29
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c6146 h t _x8 _x15 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h10 : ¬ p true 0 4 := fun t => c6147 h t h9 _x15 h1 h2 _x1 h4 h5 h6 _x29
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c4881 h h11 t _x1 h4
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c571 h h6 h13 h5 h1 t h8
  have h15 : ¬ p true 4 5 := fun t => c555 h h6 h13 _x29 h1 t h8
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  exact c400 h h4 _x1 h16 h17 h9 _x15
theorem c6149 (_x19 : p false 4 5) (_x4 : p false 0 4) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : ¬ p false 1 4 := fun t => c400 h _x2 _x1 t _x19 _x21 _x15
  have h2 : ¬ p false 1 6 := fun t => c420 h _x4 _x1 t _x15 _x14 _x19
  have h3 : ¬ p false 1 2 := fun t => c392 h _x4 _x1 t _x15 _x21 _x19
  exact c1214 h h3 h1 _x10 h2 h0 _x12 _x17 _x18
theorem c6150 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 0 4 := fun t => c6147 h t _x21 _x15 h0 h1 _x1 h3 h4 _x27 _x29
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c4881 h h6 t _x1 h3
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 4 5 := fun t => c6149 h t h6 _x21 _x15 _x10 _x18 _x1 _x14 _x12 h3 _x17
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p true 4 6 := fun t => c555 h _x27 h8 _x29 h0 h10 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c404 h h3 _x1 t h12 _x21 _x14
  have h14 : ¬ p false 1 2 := fun t => c388 h h6 _x1 t _x14 _x21 h12
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h17 : ¬ p true 0 5 := fun t => c115 h t h8 h2 h16 h15 h10
  have h18 : ¬ p true 5 6 := fun t => c551 h _x27 h8 _x29 h15 h10 t
  have h19 : ¬ p true 1 6 := fun t => c575 h _x27 h8 h4 h10 h15 t
  have h20 : ¬ p true 0 1 := fun t => c519 h _x27 t h15 h10 h4 h1
  have h21 : ¬ p true 2 6 := fun t => c363 h _x27 h8 h4 h0 h16 t
  exact c1149 h h20 _x23 h5 h17 h19 h21 h11 h18
theorem c6151 (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c1679 h _x3 _x8 _x12 _x18 t _x10 _x19 _x21)
  have h5 : ¬ p true 4 6 := fun t => c555 h _x27 h0 _x29 h2 h3 t
  have h6 : ¬ p true 1 4 := fun t => c551 h _x27 h0 _x29 t h3 h1
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  exact c402 h h4 _x1 h8 h7 _x15 _x14
theorem c6152 (_x40 : p true 4 5) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c555 h _x27 _x24 _x29 _x31 _x40 t
  have h1 : ¬ p true 1 4 := fun t => c551 h _x27 _x24 _x29 t _x40 _x42
  have h2 : ¬ p true 3 4 := fun t => c621 h _x27 _x26 _x40 t _x29 _x32
  exact c1500 h _x23 _x28 _x35 _x36 _x25 h1 h2 h0
theorem c6153 (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1499 h _x23 _x28 _x35 _x36 _x25 _x30 _x40 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c1501 h _x23 _x28 _x35 _x36 _x25 _x30 t _x40)
  exact c611 h _x27 _x26 _x31 _x29 h1 h0
theorem c6154 (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x26 : p true 0 5) (_x35 : ¬ p true 2 5) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c6152 h t _x25 _x36 _x26 _x35 _x32 _x28 _x24 _x42 _x31 _x23 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c6153 h t h0 _x25 _x36 _x26 _x35 _x28 _x31 _x23 _x27 _x29)
  have h2 : ¬ p true 4 6 := fun t => c583 h _x26 _x24 _x39 t h1 _x31
  have h3 : ¬ p true 3 4 := fun t => c563 h _x27 _x24 t h1 _x31 _x42
  exact c1498 h _x23 _x28 _x35 _x36 _x25 h3 h0 h2
theorem c6155 (_x4 : p false 0 4) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : ¬ p false 1 5 := fun t => c6142 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h3 : ¬ p false 5 6 := fun t => c6150 h t _x15 h2 _x18 _x1 _x14 _x12 h1 _x17 h0 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p false 1 3 := fun t => c6148 h t _x15 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 h9
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c355 h h0 h12 h8 t h6 h4
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c6151 h t h11 h3 h5 _x15 h2 _x18 _x1 _x14 _x12 h0 _x29)
  have h16 : ¬ p false 1 6 := fun t => c420 h _x4 _x1 t _x15 _x14 h15
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c1729 h h11 h5 _x12 _x17 _x6 h16 t h3)
  have h19 : ¬ p true 2 5 := fun t => c359 h h0 h12 h8 t h6 h17
  have h20 : ¬ p false 0 5 := fun t => c390 h t _x1 h14 _x15 h18 h15
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h20 t)
  have h22 : ¬ p true 2 6 := fun t => c373 h h0 h21 h6 _x29 h8 t
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c6154 h t h22 h21 h19 h17 h13 h12 h4 h6 h7 h1 h0 _x29)
  have h24 : ¬ p true 4 5 := fun t => c605 h h0 h23 t h10 _x29 h17
  have h25 : ¬ p true 3 4 := fun t => c599 h h0 h23 t h10 h6 h17
  have h26 : ¬ p true 1 4 := fun t => c593 h h21 h23 t h17 h7 h10
  have h27 : ¬ p true 4 6 := fun t => c609 h h21 h23 t h7 _x29 h6
  exact c1497 h h1 h13 h19 h22 h26 h25 h24 h27
theorem c6156 (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 0 5 := fun t => c402 h t _x1 h1 h3 _x15 _x14
  have h5 : ¬ p false 1 6 := fun t => c424 h h2 _x1 t h3 h0 _x14
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : ¬ p true 2 6 := fun t => c373 h _x27 h6 _x31 _x29 _x33 t
  have h9 : ¬ p true 1 2 := fun t => c371 h _x27 h6 _x31 t _x33 _x39
  have h10 : ¬ p true 2 5 := fun t => c377 h _x27 h6 t _x33 _x29 h7
  exact c1497 h _x23 h9 h10 h8 _x30 _x37 _x40 _x41
theorem c6157 (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c6142 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 5 6 := fun t => c6150 h t _x15 h0 _x18 _x1 _x14 _x12 h4 _x17 h6 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p false 0 4 := fun t => c6155 h t _x15 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c591 h h6 h10 t h1 h5 h2
  have h12 : ¬ p true 4 5 := fun t => c603 h h6 h10 t h1 _x29 h2
  have h13 : ¬ p true 2 4 := fun t => c707 h h6 h10 t h3 h5 h8
  have h14 : ¬ p true 3 4 := fun t => c595 h h6 h10 t _x29 h1 h8
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c6156 h t h14 h12 h11 _x15 h1 h2 _x1 _x14 h3 h4 h6 _x29)
  have h16 : ¬ p true 0 3 := fun t => c557 h h10 t _x29 h1 h8 h15
  have h17 : ¬ p true 0 5 := fun t => c609 h t h10 h15 h2 _x29 h1
  have h18 : ¬ p true 0 1 := fun t => c529 h h10 t h1 h5 h2 h15
  exact c1061 h h18 h4 h16 h17 h11 h13 h14 h12
theorem c6158 (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x31 : p true 1 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c595 h _x27 _x25 t _x29 _x31 _x42
  have h1 : ¬ p true 0 3 := fun t => c557 h _x25 t _x29 _x31 _x42 _x41
  exact c1061 h _x22 _x23 h1 _x26 _x30 _x34 h0 _x40
theorem c6159 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 1 5 := fun t => c6142 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : ¬ p false 2 6 := fun t => c6157 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c373 h h4 t h3 _x29 h1 h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : ¬ p true 0 1 := fun t => c291 h h4 t h3 h9 h1 h6
  have h11 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p true 2 4 := fun t => c793 h h3 _x29 h1 t _x41 _x42
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p true 0 4 := fun t => c6158 h t h13 _x42 _x41 _x30 _x40 h10 h7 h3 h11 h4 _x29
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c4881 h h16 t _x1 h12
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c355 h h4 h18 h1 t h3 _x42
  have h20 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c2063 h h5 _x12 _x6 t _x1 h8 h12 h14 h0 h20 h16 _x14)
  have h22 : ¬ p false 3 4 := fun t => c6033 h h14 h16 _x1 h17 _x14 h5 h20 h8 t _x12 _x17 _x6
  exact c2090 h h21 h17 h14 _x12 h22 _x17 h8 h0 h20 h16 _x14
theorem c6160 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c404 h h1 _x1 _x9 t _x21 _x14
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 1 5 := fun t => c6142 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 2 6 := fun t => c6157 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c373 h h6 t h5 _x29 h3 h8
  have h10 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 h1
  have h11 : ¬ p false 1 6 := fun t => c456 h _x4 h1 _x14 _x21 t _x9
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c6125 h h10 h2 t h7 h9 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c1721 h h10 _x12 t _x17 _x6 h11 h7 h2)
  exact c40 h h1 _x1 h12 h13 _x19 _x14
theorem c6161 (_x32 : p true 1 6) (_x25 : p true 0 4) (_x41 : p true 4 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c257 h _x27 _x25 t _x33 _x29 _x32
  have h1 : ¬ p true 3 4 := fun t => c599 h _x27 _x25 t _x38 _x31 _x32
  have h2 : ¬ p true 0 3 := fun t => c573 h _x25 t _x38 _x31 _x32 _x41
  exact c1061 h _x22 _x23 h2 _x26 _x30 h0 h1 _x40
theorem c6162 (_x41 : p true 4 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 1 5 := fun t => c6142 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p false 2 6 := fun t => c6157 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p true 0 1 := fun t => c291 h h5 t h3 h4 h6 h8
  have h10 : ¬ p true 0 5 := fun t => c373 h h5 t h3 _x29 h6 h8
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h12 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p true 5 6 := fun t => c6159 h t _x41 _x30 _x40 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c6160 h t h15 h0 h1 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c6161 h t h17 _x41 _x30 _x40 h9 h10 h3 h6 h12 h4 h5 _x29
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c428 h h13 _x1 h19 h15 h1 t
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 1 2 := fun t => c255 h h5 h17 h21 t _x29 h11
  have h23 : ¬ p true 2 5 := fun t => c711 h h5 h17 h21 t h4 h11
  exact c1349 h h9 h22 _x30 h18 h10 h23 _x40 h14
theorem c6163 (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 4 6 := fun t => c6162 h t _x30 _x40 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c404 h h2 _x1 h0 h4 t _x14
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p false 1 5 := fun t => c6142 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : ¬ p false 2 6 := fun t => c6157 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c373 h h10 t h9 _x29 h7 h12
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h17 : ¬ p true 2 4 := fun t => c707 h h10 _x25 t h7 h16 h6
  have h18 : ¬ p true 3 4 := fun t => c595 h h10 _x25 t _x29 h9 h6
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h20 : ¬ p true 1 2 := fun t => c3946 h _x29 h12 h3 h9 h17 t _x40 h18 h6 h16 h15 h7
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c6027 h h19 _x1 t h4 _x14 h11 h22 h14 h21 _x12 _x17 _x6)
  exact c122 h h14 h23 h21 h0 h22 _x14
theorem c6164 (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p false 2 6 := fun t => c6157 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p true 4 6 := fun t => c6162 h t _x30 _x40 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c404 h h3 _x1 h4 h6 t _x14
  have h8 : ¬ p false 1 6 := fun t => c424 h h3 _x1 t h6 h0 _x14
  have h9 : ¬ p true 0 4 := fun t => c6163 h t _x30 _x40 _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c4881 h h10 t _x1 h3
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c1730 h h11 t _x12 _x17 _x6 h8 h1 h7)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c1720 h h11 _x12 t _x17 _x6 h8 h1 h7)
  exact c40 h h3 _x1 h12 h13 h0 _x14
theorem c6165 (_x40 : ¬ p true 4 5) (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p false 1 5 := fun t => c6142 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 2 6 := fun t => c6157 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c373 h h3 t h2 _x29 h0 h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h9 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c6164 h t _x40 _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h14 : ¬ p true 0 4 := fun t => c591 h h3 t h13 h2 h11 h8
  have h15 : ¬ p true 4 6 := fun t => c847 h h2 h13 t h5 h0 h11
  have h16 : ¬ p true 2 4 := fun t => c833 h h2 h13 t h5 h8 h11
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h20 : ¬ p false 0 3 := fun t => c4881 h h17 t _x1 h10
  have h21 : ¬ p false 1 6 := fun t => c424 h h10 _x1 t h18 h12 _x14
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : ¬ p true 1 2 := fun t => c363 h h3 h22 h11 h2 t h5
  have h24 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h23)
  have h25 : ¬ p false 3 4 := fun t => c6033 h h19 h17 _x1 h20 _x14 h4 h24 h7 t _x12 _x17 _x6
  have h26 : ¬ p false 5 6 := fun t => c388 h h17 _x1 h24 _x14 t h18
  exact c1720 h h20 _x12 h25 _x17 _x6 h21 h4 h26
theorem c6166 (_x18 : ¬ p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h6 : ¬ p false 1 5 := fun t => c6142 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c6157 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p true 0 5 := fun t => c373 h h4 t h7 _x29 h0 h9
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c6165 h t _x18 _x1 _x14 _x12 _x17 _x6 _x29)
  have h13 : ¬ p true 0 4 := fun t => c725 h h4 t h12 h3 h0 h9
  have h14 : ¬ p true 4 6 := fun t => c799 h h7 _x29 h0 h9 t h12
  have h15 : ¬ p true 2 4 := fun t => c819 h h7 _x29 h5 h9 t h12
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h19 : ¬ p false 0 3 := fun t => c4881 h h16 t _x1 h2
  have h20 : ¬ p false 1 6 := fun t => c422 h h11 _x1 t h17 h18 _x14
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p true 1 2 := fun t => c363 h h4 h21 h3 h7 t h9
  have h24 : ¬ p true 1 4 := fun t => c845 h h22 t h12 h3 h0 h9
  have h25 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h23)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  exact c2063 h h8 _x12 _x6 h20 _x1 h11 h2 h18 h26 h25 h16 _x14
theorem c6167 (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c164 h _x2 _x1 t _x18 _x20 _x13
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c1730 h _x3 h0 _x12 _x17 _x6 t _x15 _x21)
  have h6 : ¬ p false 1 5 := fun t => c6107 h h5 _x20 h4 t _x1 _x14 h1 _x2 h2 h3
  have h7 : ¬ p false 4 5 := fun t => c424 h _x2 _x1 h5 _x20 t _x14
  have h8 : ¬ p false 0 5 := fun t => c422 h t _x1 h5 _x20 _x13 _x14
  have h9 : ¬ p false 3 4 := fun t => c184 h _x2 _x1 h5 _x18 t _x13
  exact c1684 h _x3 h0 _x12 h9 h8 h6 h7 _x21
theorem c6168 (_x20 : p false 4 6) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 5 6 := fun t => c404 h _x2 _x1 _x9 _x20 t _x14
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c671 h h3 h1 h2 t _x40 h5
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c164 h _x2 _x1 t _x18 _x20 h7
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c6167 h t h7 h4 _x20 h0 _x18 _x1 _x14 _x12 _x2 _x17 _x6)
  have h10 : ¬ p false 3 4 := fun t => c172 h _x2 _x1 _x9 t _x18 h9
  have h11 : ¬ p false 0 5 := fun t => c402 h t _x1 _x9 _x20 h9 _x14
  have h12 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t _x14 h9 _x20
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c1684 h h0 h8 _x12 h10 h11 h12 t h4)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h16 : ¬ p true 1 6 := fun t => c567 h h3 h1 h13 _x40 h15 t
  have h17 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t _x20 h14 _x14
  exact c11 h h17 h16
theorem c6169 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 h1
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p false 4 6 := fun t => c6168 h t _x4 h6 _x40 h5 _x1 _x14 _x12 h1 _x17 _x6
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 1 5 := fun t => c555 h h4 h3 _x29 t _x40 h8
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : ¬ p true 0 1 := fun t => c507 h h4 t _x29 h11 _x40 h8
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : ¬ p true 2 5 := fun t => c675 h h4 h3 h13 t _x40 h8
  have h15 : ¬ p false 3 4 := fun t => c172 h h1 _x1 h6 t h5 _x15
  have h16 : ¬ p false 1 3 := fun t => c222 h _x4 h1 _x15 h5 t h6
  have h17 : ¬ p false 5 6 := fun t => c464 h _x4 h1 _x15 t h10 h6
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h19 : ¬ p false 0 5 := fun t => c6131 h _x4 h6 h17 h7 h16 _x15 t _x1 _x14 _x12 h1 _x17 _x6
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h22 : ¬ p true 2 4 := fun t => c671 h h4 h3 h13 t _x40 h20
  have h23 : ¬ p true 2 6 := fun t => c741 h h4 h21 _x40 h18 h13 t
  have h24 : ¬ p true 1 6 := fun t => c621 h h4 h21 _x40 h18 _x29 t
  exact c1193 h h12 _x30 h9 h24 h0 h22 h14 h23
theorem c6170 (_x4 : p false 0 4) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 h4
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p false 4 6 := fun t => c6168 h t _x4 h0 _x40 h1 _x1 _x14 _x12 h4 _x17 _x6
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 2 6 := fun t => c6169 h t _x4 _x30 _x40 _x1 _x14 _x12 _x17 _x6 _x29
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c679 h t h8 h2 h12 h10 _x40
  have h14 : ¬ p true 2 4 := fun t => c695 h h6 h8 h5 _x40 t h12
  have h15 : ¬ p true 1 2 := fun t => c785 h _x29 t h12 h10 _x40 h5
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h15)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c2063 h h11 _x12 _x6 t _x1 h16 h4 h17 h0 h18 _x4 _x14)
  have h20 : ¬ p false 3 4 := fun t => c6033 h h17 _x4 _x1 h7 _x14 h11 h18 h16 t _x12 _x17 _x6
  exact c2090 h h19 h7 h17 _x12 h20 _x17 h16 h0 h18 _x4 _x14
theorem c6171 (_x34 : ¬ p true 2 4) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 3 := fun t => c212 h t h2 h3 h1 h0 _x18
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c555 h _x27 h5 _x29 t _x40 _x41
  have h7 : ¬ p true 2 5 := fun t => c675 h _x27 h5 _x33 t _x40 _x41
  exact c1193 h _x22 _x30 h6 _x32 _x23 _x34 h7 _x36
theorem c6172 (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 1 6 := fun t => c605 h _x27 h1 _x40 h0 _x29 t
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p true 2 6 := fun t => c725 h _x27 h1 _x40 h0 h4 t
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p true 0 1 := fun t => c507 h _x27 t _x29 h0 _x40 h9
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c6171 h t h10 h9 h2 h5 _x30 _x40 _x18 h4 _x23 _x27 _x29)
  have h12 : ¬ p true 0 5 := fun t => c735 h _x27 t h0 h4 h11 h9
  have h13 : ¬ p true 5 6 := fun t => c707 h _x27 h1 h11 h4 h0 t
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : ¬ p false 1 3 := fun t => c282 h h14 _x1 t _x18 h6 _x14
  have h17 : ¬ p false 4 5 := fun t => c458 h h14 h8 h6 h3 h7 t
  have h18 : ¬ p false 2 4 := fun t => c396 h h14 _x1 h7 t h6 h15
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c1633 h t h16 _x12 _x17 _x4 h18 h17 _x20)
  have h20 : ¬ p false 1 2 := fun t => c366 h h14 h19 _x18 h3 t _x14
  have h21 : ¬ p false 1 5 := fun t => c332 h h19 h8 _x14 t h3 _x18
  have h22 : p true 1 2 := Classical.byContradiction (fun t => c7 h h20 t)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h24 : ¬ p true 3 6 := fun t => c751 h h23 h22 h4 t h9 _x40
  have h25 : ¬ p true 0 3 := fun t => c227 h _x27 t _x29 h22 h11 h9
  exact c1155 h h10 _x23 h25 h12 h2 h5 h24 h13
theorem c6173 (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p false 0 4 := fun t => c6170 h t _x30 _x40 _x1 _x14 _x12 _x17 _x6 _x29
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c725 h h5 h8 _x40 h4 h1 t
  have h10 : ¬ p true 1 6 := fun t => c605 h h5 h8 _x40 h4 _x29 t
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : ¬ p false 3 4 := fun t => c172 h h3 _x1 h6 t h0 h11
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c6172 h t h7 _x30 _x40 h0 _x1 _x14 _x12 h2 _x17 h5 _x29)
  have h15 : ¬ p false 5 6 := fun t => c404 h h3 _x1 h6 h14 t _x14
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c707 h h5 h8 t h1 h4 h16
  have h18 : ¬ p true 1 5 := fun t => c595 h h5 h8 h13 _x29 t h16
  have h19 : ¬ p true 2 5 := fun t => c715 h h5 h8 h13 h1 t h16
  have h20 : ¬ p true 0 1 := fun t => c503 h h5 t _x29 h13 _x40 h16
  exact c1193 h h20 _x30 h18 h10 h2 h17 h19 h9
theorem c6174 (_x9 : p false 1 4) (_x20 : p false 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c6173 h t _x40 _x1 _x14 _x12 _x17 _x6 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h2 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p false 5 6 := fun t => c404 h h3 _x1 _x9 _x20 t _x14
  have h7 : ¬ p false 0 4 := fun t => c6168 h _x20 t _x9 _x40 h1 _x1 _x14 _x12 h3 _x17 _x6
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  exact c587 h h5 h9 h0 _x29 h4 h8
theorem c6175 (_x25 : p true 0 4) (_x34 : ¬ p true 2 4) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 5 6 := fun t => c587 h _x27 _x25 _x30 _x29 h3 t
  have h5 : ¬ p true 1 6 := fun t => c605 h _x27 _x25 _x40 h3 _x29 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h8 : ¬ p false 1 5 := fun t => c416 h h2 _x1 t h6 _x20 h0
  have h9 : ¬ p false 3 4 := fun t => c184 h h2 _x1 h7 _x18 t h0
  have h10 : ¬ p false 0 5 := fun t => c422 h t _x1 h7 _x20 h0 _x14
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h13 : ¬ p true 3 6 := fun t => c6143 h h6 h9 _x20 h8 t _x1 _x14 _x12 h2 _x17 _x27
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h15 : ¬ p true 1 2 := fun t => c141 h h14 _x25 h12 h1 t h11
  have h16 : ¬ p true 2 5 := fun t => c133 h h14 _x25 _x30 _x29 h1 t
  have h17 : ¬ p true 4 6 := fun t => c611 h _x27 h14 h11 _x29 h12 t
  exact c1597 h _x23 h15 _x34 h16 h5 h13 h17 h4
theorem c6176 (_x34 : ¬ p true 2 4) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 0 4 := fun t => c6175 h t _x34 _x20 _x30 _x40 _x18 _x1 _x14 _x12 _x23 _x17 _x27 _x29
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c4881 h h4 t _x1 h0
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c551 h _x27 h6 _x29 _x30 _x40 t
  have h8 : ¬ p true 1 6 := fun t => c575 h _x27 h6 h1 _x40 _x30 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  exact c426 h h4 _x1 h10 h9 _x14 h2
theorem c6177 (_x4 : p false 0 4) (_x34 : p true 2 4) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 _x2
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c231 h _x27 h3 _x29 _x30 _x34 t
  have h5 : ¬ p true 5 6 := fun t => c671 h _x27 h3 h0 _x34 _x40 t
  have h6 : ¬ p true 1 6 := fun t => c575 h _x27 h3 h1 _x40 _x30 t
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h9 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t _x14 h7 _x20
  have h10 : ¬ p false 1 2 := fun t => c388 h _x4 _x1 t _x14 h8 _x20
  have h11 : ¬ p false 3 4 := fun t => c654 h _x4 _x2 _x14 h8 _x18 t
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : ¬ p true 3 6 := fun t => c6143 h h8 h11 _x20 h9 t _x1 _x14 _x12 _x2 _x17 _x27
  have h16 : ¬ p true 0 1 := fun t => c67 h h3 t h12 _x40 _x34 h0
  exact c3772 h h16 _x40 h4 h12 h15 h14 h0 _x29 _x34 _x30 h6 h5 h13
theorem c6178 (_x13 : p false 2 4) (_x24 : p true 0 3) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x34 : p true 2 4) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t _x21 _x20 _x13
  have h1 : ¬ p false 0 5 := fun t => c422 h t _x1 _x11 _x20 _x13 _x14
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h1 t)
  exact c119 h h3 _x24 _x33 _x34 _x30 h2
theorem c6179 (_x24 : p true 0 3) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x34 : p true 2 4) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x30 : p true 1 4) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c424 h _x2 _x1 _x11 _x20 t _x14
  have h1 : ¬ p false 1 3 := fun t => c284 h _x2 _x1 t _x18 _x21 _x14
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 2 4 := fun t => c6178 h t _x24 _x11 _x21 _x34 _x20 _x30 _x1 _x14 h3 _x2
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c1636 h t h1 _x12 _x17 _x4 _x9 h5 h0)
  have h7 : ¬ p false 1 2 := fun t => c268 h h6 _x1 t _x14 _x21 _x18
  have h8 : ¬ p false 1 5 := fun t => c332 h h6 _x2 _x14 t _x11 _x18
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  exact c127 h h2 _x24 h4 h10 h9 _x34
theorem c6180 (_x20 : p false 4 6) (_x40 : p true 4 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c6173 h t _x40 _x1 _x14 _x12 _x17 _x6 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : ¬ p false 1 4 := fun t => c6174 h t _x20 _x40 _x1 _x14 _x12 _x17 _x6 _x29
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c6176 h t _x20 h0 _x40 h1 _x1 _x14 _x12 h3 _x17 h6 _x29)
  have h9 : ¬ p false 0 4 := fun t => c6177 h t h8 _x20 h0 _x40 h1 _x1 _x14 _x12 h4 _x17 h6 _x29
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 2 6 := fun t => c253 h h6 h10 h0 _x29 h2 t
  have h12 : ¬ p true 5 6 := fun t => c587 h h6 h10 h0 _x29 h5 t
  have h13 : ¬ p true 1 6 := fun t => c605 h h6 h10 _x40 h5 _x29 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p true 0 3 := fun t => c6179 h t h15 h14 h9 h8 h7 _x20 h0 h1 _x1 _x14 _x12 h4 _x17
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 1 2 := fun t => c268 h h17 _x1 t _x14 h14 h1
  have h19 : ¬ p false 1 5 := fun t => c332 h h17 h4 _x14 t h15 h1
  have h20 : ¬ p false 3 4 := fun t => c656 h h17 h4 _x14 h14 _x20 t
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h24 : ¬ p true 3 6 := fun t => c6143 h h14 h20 _x20 h19 t _x1 _x14 _x12 h4 _x17 h6
  have h25 : ¬ p true 0 1 := fun t => c25 h h10 t h21 h2 h5 _x40
  exact c3772 h h25 _x40 h11 h22 h24 h23 h2 _x29 h8 h0 h13 h12 h21
theorem c6181 (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x23 : ¬ p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1155 h _x22 _x23 _x24 _x26 _x32 _x36 t _x42)
  have h2 : ¬ p false 1 2 := fun t => c268 h h0 _x1 t _x14 _x21 _x18
  have h3 : ¬ p true 1 2 := fun t => c255 h _x27 _x25 _x34 t _x29 h1
  exact c7 h h2 h3
theorem c6182 (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x11 : p false 1 6) (_x8 : ¬ p false 1 3) (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1634 h _x3 _x8 _x12 _x17 _x4 _x9 t _x20)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1635 h _x3 _x8 _x12 _x17 _x4 _x9 t _x20)
  exact c418 h _x5 _x1 _x11 _x15 h1 h0
theorem c6183 (_x4 : ¬ p false 0 4) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x22 : ¬ p true 0 1) (_x20 : ¬ p false 4 6) (_x30 : p true 1 4) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 1 3 := fun t => c284 h h1 _x1 t _x18 _x21 _x14
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : ¬ p true 0 5 := fun t => c615 h _x27 t h3 _x29 _x30 h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : ¬ p true 2 6 := fun t => c253 h _x27 h8 _x30 _x29 h7 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c6181 h t h9 h8 _x32 _x34 _x42 _x21 _x22 h5 _x18 _x1 _x14 _x23 _x27 _x29)
  have h12 : ¬ p true 1 5 := fun t => c571 h _x27 h11 h3 t _x30 h4
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c332 h t h1 _x14 h13 h0 _x18
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c6182 h t h14 h10 _x4 h0 h2 h6 _x20 _x1 _x12 _x17)
  have h16 : ¬ p false 2 4 := fun t => c396 h h6 _x1 h15 t h10 _x21
  have h17 : ¬ p false 4 5 := fun t => c400 h h1 _x1 h15 t _x21 h10
  exact c1633 h h14 h2 _x12 _x17 _x4 h16 h17 _x20
theorem c6184 (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x22 : ¬ p true 0 1) (_x20 : ¬ p false 4 6) (_x30 : p true 1 4) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p false 1 3 := fun t => c284 h h0 _x1 t _x18 _x21 _x14
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c6183 h t _x32 _x34 _x42 _x21 _x22 _x20 _x30 _x18 _x1 _x14 _x12 _x23 _x17 _x27 _x29)
  have h4 : ¬ p false 0 3 := fun t => c4881 h h3 t _x1 h0
  have h5 : ¬ p false 1 4 := fun t => c456 h h3 h0 _x14 _x21 h2 t
  have h6 : ¬ p false 2 4 := fun t => c426 h h3 _x1 h2 _x21 _x14 t
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c1632 h h4 h1 _x12 _x17 h5 h6 t _x20)
  have h9 : ¬ p true 2 6 := fun t => c231 h _x27 h7 _x29 _x30 _x34 t
  have h10 : ¬ p false 2 6 := fun t => c420 h h3 _x1 h2 t _x14 h8
  exact c15 h h10 h9
theorem c6185 (_x34 : p true 2 4) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : ¬ p true 0 1 := fun t => c507 h _x27 t _x29 h0 _x40 h1
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c6184 h t _x34 _x42 _x21 h2 _x20 _x30 _x18 _x1 _x14 _x12 _x23 _x17 _x27 _x29)
  have h6 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 h0 _x29 h5
  have h7 : ¬ p true 0 3 := fun t => c239 h _x27 t h3 _x34 _x30 h5
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  exact c4881 h h8 h9 _x1 h4
theorem c6186 (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c507 h _x27 t _x29 _x38 _x40 _x41
  have h1 : ¬ p true 0 5 := fun t => c615 h _x27 t _x38 _x29 _x30 _x41
  have h2 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 _x38 _x29 _x32
  have h3 : ¬ p true 1 2 := fun t => c747 h _x32 t _x33 _x38 _x40 _x41
  have h4 : ¬ p true 2 5 := fun t => c795 h _x32 _x29 _x33 t _x40 _x41
  have h5 : ¬ p true 2 6 := fun t => c845 h _x32 _x30 _x40 _x38 _x33 t
  have h6 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 _x30 _x32
  exact c958 h h0 h6 h2 h1 h3 _x34 h4 h5
theorem c6187 (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p false 1 3 := fun t => c284 h h0 _x1 t _x18 _x21 _x14
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : ¬ p true 0 5 := fun t => c615 h _x27 t h2 _x29 _x30 h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 0 1 := fun t => c507 h _x27 t _x29 h2 _x40 h3
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 2 4 := fun t => c6185 h t _x42 _x21 _x20 _x30 _x40 _x18 _x1 _x14 _x12 _x23 _x17 _x27 _x29
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p true 1 6 := fun t => c6186 h t h8 h3 _x30 _x40 h7 h2 _x27 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c428 h h0 _x1 h11 _x21 t h9
  have h13 : ¬ p false 0 4 := fun t => c426 h t _x1 h11 _x21 _x14 h9
  have h14 : ¬ p false 1 4 := fun t => c444 h h5 h0 h9 t h11 _x21
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c1634 h t h1 _x12 _x17 h13 h14 h12 _x20)
  have h17 : ¬ p true 2 6 := fun t => c253 h _x27 h15 _x30 _x29 h7 t
  have h18 : ¬ p false 1 2 := fun t => c268 h h16 _x1 t _x14 _x21 _x18
  have h19 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c251 h _x27 h15 _x30 h19 h7 t
  have h21 : ¬ p true 0 3 := fun t => c235 h _x27 t h7 h19 _x30 h3
  exact c1155 h h6 _x23 h21 h4 h10 h17 h20 _x42
theorem c6188 (_x21 : p false 5 6) (_x20 : ¬ p false 4 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x23 : ¬ p true 0 2) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c6187 h t _x21 _x20 _x30 _x40 _x18 _x1 _x14 _x12 _x23 _x17 _x27 _x29)
  have h4 : ¬ p true 0 3 := fun t => c551 h _x27 t _x29 _x30 _x40 h3
  have h5 : ¬ p true 1 2 := fun t => c749 h _x30 t h1 h2 h3 h0
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  exact c268 h h6 _x1 h7 _x14 _x21 _x18
theorem c6189 (_x40 : p true 4 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c6173 h t _x40 _x1 _x14 _x12 _x17 _x6 _x29)
  have h6 : ¬ p false 4 6 := fun t => c6180 h t _x40 _x1 _x14 _x12 _x17 _x6 _x29
  have h7 : ¬ p false 5 6 := fun t => c6188 h t h6 h5 _x40 h0 _x1 _x14 _x12 h1 _x17 h4 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c551 h h4 t _x29 h5 _x40 h8
  have h10 : ¬ p true 0 4 := fun t => c587 h h4 t h5 _x29 h3 h8
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  exact c4881 h h12 h11 _x1 h2
theorem c6190 (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c420 h _x4 _x1 _x11 t _x14 _x19
  have h1 : ¬ p false 3 4 := fun t => c538 h _x5 _x1 _x11 _x18 t _x19
  exact c1718 h _x3 _x12 h1 _x17 _x6 h0 _x20 _x21
theorem c6191 (_x30 : p true 1 4) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p true 4 5 := fun t => c6189 h t _x1 _x14 _x12 _x17 _x6 _x29
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : ¬ p true 0 4 := fun t => c587 h h8 t _x30 _x29 h7 h1
  have h10 : ¬ p true 0 5 := fun t => c615 h h8 t h7 _x29 _x30 h0
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p false 0 3 := fun t => c4881 h h11 t _x1 h6
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c571 h h8 h14 h7 t _x30 h0
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c6190 h t h13 h12 h11 _x20 _x21 h3 h4 _x1 _x14 _x12 _x17 _x6
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c1719 h h13 _x12 t _x17 _x6 h17 _x20 _x21)
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c1729 h h13 t _x12 _x17 _x6 h17 _x20 _x21)
  exact c98 h h11 h6 _x14 h16 h19 h18
theorem c6192 (_x11 : ¬ p false 1 6) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1719 h _x3 _x12 t _x17 _x6 _x11 _x20 _x21)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1729 h _x3 t _x12 _x17 _x6 _x11 _x20 _x21)
  exact c40 h _x2 _x1 h1 h0 _x19 _x14
theorem c6193 (_x15 : ¬ p false 2 6) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c1728 h _x3 t _x12 _x17 _x6 _x15 _x20 _x21)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1718 h _x3 _x12 t _x17 _x6 _x15 _x20 _x21)
  exact c40 h _x2 _x1 h0 h1 _x19 _x14
theorem c6194 (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c6191 h t _x20 _x21 _x1 _x14 _x12 _x17 _x6 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 4 5 := fun t => c6189 h t _x1 _x14 _x12 _x17 _x6 _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c6192 h t _x3 _x20 _x21 h5 _x1 _x14 _x12 h9 _x17 _x6)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c6193 h t _x3 _x20 _x21 h5 _x1 _x14 _x12 h9 _x17 _x6)
  have h15 : ¬ p false 0 5 := fun t => c458 h t h9 h14 h13 h1 h5
  have h16 : ¬ p false 0 4 := fun t => c420 h t _x1 h13 h14 _x14 h5
  have h17 : ¬ p false 3 4 := fun t => c172 h h9 _x1 h1 t h6 h14
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h21 : ¬ p true 2 6 := fun t => c717 h h18 h19 h20 h7 t h3
  have h22 : ¬ p true 2 5 := fun t => c731 h h11 h18 t h7 h20 h2
  have h23 : ¬ p true 1 6 := fun t => c607 h h18 h19 h2 t _x29 h10
  have h24 : ¬ p true 1 5 := fun t => c611 h h11 h18 t _x29 h20 h2
  have h25 : ¬ p true 2 4 := fun t => c673 h h18 h12 h7 t h2 h3
  have h26 : ¬ p true 0 1 := fun t => c505 h h18 t _x29 h20 h2 h3
  exact c1193 h h26 h0 h24 h23 h8 h25 h22 h21
theorem c6195 (_x20 : ¬ p false 4 6) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : ¬ p true 4 5 := fun t => c6189 h t _x1 _x14 _x12 _x17 _x6 _x29
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : ¬ p true 1 4 := fun t => c6191 h t _x20 _x21 _x1 _x14 _x12 _x17 _x6 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c6194 h t _x20 _x21 _x1 _x14 _x12 _x17 _x6 _x29)
  have h13 : ¬ p false 0 4 := fun t => c4881 h t h12 _x1 h6
  have h14 : ¬ p false 1 3 := fun t => c104 h h12 h6 _x14 h2 h11 t
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : ¬ p true 2 4 := fun t => c707 h h8 h15 t h4 h7 h0
  have h17 : ¬ p true 0 1 := fun t => c509 h h15 t _x29 h7 h0 h9
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : ¬ p false 1 6 := fun t => c212 h h12 h6 h18 h11 t h3
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c1714 h h14 _x12 t _x17 _x6 h19 _x20 _x21)
  have h22 : ¬ p true 0 5 := fun t => c607 h t h15 h9 h20 _x29 h7
  have h23 : ¬ p false 1 5 := fun t => c100 h h12 h6 _x14 t h11 h21
  have h24 : ¬ p true 1 5 := fun t => c6158 h h15 h16 h0 h9 h10 h1 h17 h22 t h5 h8 _x29
  exact c10 h h23 h24
theorem c6196 (_x25 : p true 0 4) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c6189 h t _x1 _x14 _x12 _x17 _x6 _x29
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c6195 h t _x21 _x1 _x14 _x12 _x17 _x6 _x29)
  have h5 : ¬ p false 1 6 := fun t => c424 h h1 _x1 t h4 h3 _x14
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h8 : ¬ p false 0 3 := fun t => c652 h t h1 _x14 h3 h4 h7
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : ¬ p true 1 4 := fun t => c587 h h12 _x25 t _x29 h11 h9
  have h14 : ¬ p true 2 4 := fun t => c707 h h12 _x25 t h10 h11 h9
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c6167 h t h16 _x21 h4 h8 h7 _x1 _x14 _x12 h1 _x17 _x6)
  have h18 : ¬ p false 3 4 := fun t => c172 h h1 _x1 h15 t h7 h17
  have h19 : ¬ p false 0 5 := fun t => c402 h t _x1 h15 h4 h17 _x14
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  exact c597 h h21 _x25 h20 _x29 h6 h9
theorem c6197 (_x16 : ¬ p false 3 4) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c6196 h t _x21 _x1 _x14 _x12 _x17 _x6 _x29
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h3 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c6189 h t _x1 _x14 _x12 _x17 _x6 _x29
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c6195 h t _x21 _x1 _x14 _x12 _x17 _x6 _x29)
  have h8 : ¬ p false 0 3 := fun t => c652 h t h4 _x14 h6 h7 h2
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 1 6 := fun t => c424 h h4 _x1 t h7 h6 _x14
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c1720 h h8 _x12 _x16 _x17 _x6 h10 t _x21)
  have h17 : ¬ p false 1 5 := fun t => c408 h h1 _x1 t _x14 h16 h7
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 1 2 := fun t => c355 h h14 h9 h13 t h18 h12
  have h20 : ¬ p true 1 4 := fun t => c563 h h14 h9 h15 t h18 h12
  have h21 : ¬ p true 2 5 := fun t => c359 h h14 h9 h13 t h18 h11
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h19)
  have h23 : ¬ p false 0 5 := fun t => c390 h t _x1 h22 h16 h7 h6
  have h24 : p true 0 5 := Classical.byContradiction (fun t => c5 h h23 t)
  have h25 : ¬ p true 2 6 := fun t => c373 h h14 h24 h18 _x29 h13 t
  exact c6153 h h20 h5 h0 h25 h24 h21 h19 h18 h3 h14 _x29
theorem c6198 (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 5 := fun t => c6189 h t _x1 _x14 _x12 _x17 _x6 _x29
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c6195 h t _x21 _x1 _x14 _x12 _x17 _x6 _x29)
  have h9 : ¬ p false 1 6 := fun t => c424 h h5 _x1 t h8 h1 _x14
  have h10 : ¬ p false 0 3 := fun t => c652 h t h5 _x14 h1 h8 h2
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c6196 h t _x21 _x1 _x14 _x12 _x17 _x6 _x29
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c6197 h t _x21 _x1 _x14 _x12 _x17 _x6 _x29)
  have h15 : ¬ p false 1 3 := fun t => c40 h h5 _x1 t h14 h1 _x14
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c1730 h h10 h15 _x12 _x17 _x6 h9 t _x21)
  have h17 : ¬ p false 1 5 := fun t => c408 h h13 _x1 t _x14 h16 h8
  have h18 : ¬ p false 1 2 := fun t => c150 h h13 _x1 t h16 h2 h14
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h h18 t)
  exact c355 h h6 h11 h3 h20 h19 h7
theorem c6199 (_x4 : p false 0 4) (_x10 : ¬ p false 1 5) (_x3 : ¬ p false 0 3) (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t _x20 _x21 _x14
  have h1 : ¬ p false 1 2 := fun t => c388 h _x4 _x1 t _x14 _x21 _x20
  have h2 : ¬ p false 3 4 := fun t => c654 h _x4 _x2 _x14 _x21 _x18 t
  exact c1216 h h1 h0 _x10 _x11 _x3 _x12 h2 _x17
theorem c6200 (_x20 : p false 4 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x2 : p false 0 2) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c284 h _x2 _x1 t _x18 _x21 _x14
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t _x20 _x19 _x14
  have h5 : ¬ p false 0 3 := fun t => c652 h t _x2 _x14 _x19 _x20 _x18
  have h6 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t _x20 _x21 _x14
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h10 : ¬ p true 2 4 := fun t => c239 h h3 h8 h1 t h9 h7
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t _x21 _x20 h11
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p false 0 4 := fun t => c6199 h t h12 h5 h4 _x20 _x21 _x18 _x1 _x14 _x12 _x2 _x17
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c862 h h5 h14 t _x6 h0 h6 h12 h4)
  have h17 : ¬ p true 3 4 := fun t => c599 h h3 h15 t h2 h13 h7
  have h18 : ¬ p false 3 4 := fun t => c636 h h16 _x2 h11 t _x18 _x21
  exact c16 h h18 h17
theorem c6201 (_x11 : ¬ p false 1 6) (_x25 : p true 0 4) (_x3 : ¬ p false 0 3) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x40 : ¬ p true 4 5) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c1731 h _x3 _x8 _x12 _x17 _x6 _x11 t _x20)
  have h10 : ¬ p true 2 4 := fun t => c257 h h7 _x25 t h3 _x29 h8
  have h11 : ¬ p true 1 5 := fun t => c573 h _x25 h0 h6 t h8 h1
  have h12 : ¬ p true 0 5 := fun t => c607 h t _x25 h1 h8 _x29 h6
  have h13 : ¬ p true 1 2 := fun t => c237 h _x25 h0 h3 t h8 h1
  have h14 : ¬ p false 1 4 := fun t => c400 h h5 _x1 t h2 _x21 h9
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c587 h h7 _x25 h15 _x29 h6 t
  have h17 : ¬ p true 2 6 := fun t => c241 h _x25 h0 h3 t h8 h15
  exact c1549 h h4 h13 h10 h17 h12 h11 _x40 h16
theorem c6202 (_x25 : p true 0 4) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h4 : ¬ p true 4 5 := fun t => c6189 h t _x1 _x14 _x12 _x17 _x6 _x29
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c6198 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h7 : ¬ p false 4 6 := fun t => c6200 h t h6 h5 h3 _x1 _x14 _x12 h2 _x17 _x6
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 1 3 := fun t => c284 h h2 _x1 t h3 h6 _x14
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c6201 h t _x25 _x3 h7 h9 h6 h4 _x1 _x12 _x17 _x6 _x29)
  have h14 : ¬ p false 2 4 := fun t => c428 h h2 _x1 h13 h6 h5 t
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c707 h h12 _x25 h15 h10 h11 t
  have h17 : ¬ p true 0 5 := fun t => c735 h h12 t h11 h10 h15 h8
  have h18 : ¬ p true 0 1 := fun t => c155 h h12 t _x29 h10 h15 h8
  have h19 : ¬ p true 1 2 := fun t => c227 h h12 h0 _x29 t h15 h8
  have h20 : ¬ p true 2 5 := fun t => c691 h h12 h0 h11 t h15 h8
  have h21 : ¬ p true 1 6 := fun t => c257 h h12 _x25 h15 h10 _x29 t
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1349 h h18 h19 t h21 h17 h20 h4 h16)
  exact c6184 h h21 h15 h16 h6 h18 h7 h22 h3 _x1 _x14 _x12 h1 _x17 h12 _x29
theorem c6203 (_x11 : p false 1 6) (_x4 : p false 0 4) (_x24 : p true 0 3) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 4 := fun t => c428 h _x2 _x1 _x11 _x21 _x19 t
  have h1 : ¬ p false 1 2 := fun t => c440 h _x4 _x2 t _x11 _x21 _x19
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  exact c227 h _x27 _x24 _x29 h3 h2 _x41
theorem c6204 (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h3 : ¬ p true 4 5 := fun t => c6189 h t _x1 _x14 _x12 _x17 _x6 _x29
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c6198 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h6 : ¬ p false 4 6 := fun t => c6200 h t h5 h4 h2 _x1 _x14 _x12 h1 _x17 _x6
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p false 1 3 := fun t => c284 h h1 _x1 t h2 h5 _x14
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h12 : ¬ p true 0 4 := fun t => c6202 h t _x3 _x1 _x14 _x12 _x17 _x6 _x29
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c6203 h t h13 h11 h7 h5 h4 _x1 h1 h10 _x29
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c1731 h _x3 h8 _x12 _x17 _x6 h14 t h6)
  have h16 : ¬ p false 1 2 := fun t => c392 h h13 _x1 t h15 h5 h4
  have h17 : ¬ p false 1 4 := fun t => c400 h h1 _x1 t h4 h5 h15
  have h18 : p true 1 2 := Classical.byContradiction (fun t => c7 h h16 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  exact c235 h h10 h11 h9 h18 h19 h7
theorem c6205 (_x1 : p false 0 1) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c6166 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h6 : ¬ p true 4 5 := fun t => c6189 h t _x1 _x14 _x12 _x17 _x6 _x29
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c6198 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h9 : ¬ p false 4 6 := fun t => c6200 h t h8 h7 h5 _x1 _x14 _x12 h2 _x17 _x6
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c6204 h t _x1 _x14 _x12 _x17 _x6 _x29)
  have h12 : ¬ p false 0 4 := fun t => c4881 h t h11 _x1 h2
  have h13 : ¬ p false 2 4 := fun t => c640 h h11 h2 t h7 h8 h5
  have h14 : ¬ p false 1 4 := fun t => c520 h h11 _x1 t h7 h8 h5
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h18 : ¬ p true 5 6 := fun t => c707 h h4 h15 h16 h0 h3 t
  have h19 : ¬ p true 0 1 := fun t => c155 h h4 t _x29 h0 h16 h10
  have h20 : ¬ p true 1 6 := fun t => c257 h h4 h15 h16 h0 _x29 t
  exact c6184 h h20 h16 h18 h8 h19 h9 h17 h5 _x1 _x14 _x12 h1 _x17 h4 _x29
theorem c6206 (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x6 : ¬ p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h3 : ¬ p true 2 4 := fun t => c155 h h2 h1 _x29 h0 t _x41
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 0 2 := fun t => c6091 h t _x17 _x6 _x29
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p true 4 5 := fun t => c507 h h2 h1 _x29 h7 t _x41
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c640 h _x3 h6 h4 h9 _x21 t
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h13 : ¬ p true 2 6 := fun t => c157 h h12 h1 _x29 h0 t _x41
  have h14 : ¬ p true 5 6 := fun t => c509 h h12 h1 _x29 h7 t _x41
  have h15 : ¬ p true 1 2 := fun t => c145 h h12 h1 t h0 h11 _x41
  have h16 : ¬ p true 1 5 := fun t => c529 h h12 h1 t h7 h11 _x41
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p true 0 5 := Classical.byContradiction (fun t => c1549 h h5 h15 h3 h13 t h16 h8 h14)
  have h20 : ¬ p false 3 4 := fun t => c668 h _x3 h6 h17 _x21 h9 t
  have h21 : ¬ p false 1 3 := fun t => c344 h _x3 h6 h17 _x21 h18 t
  have h22 : ¬ p true 1 6 := fun t => c607 h h19 h12 _x41 t _x29 h7
  have h23 : ¬ p true 1 4 := fun t => c615 h h2 h19 h7 _x29 t _x41
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c967 h _x1 _x4 t _x6 _x12 h20 _x17 h10)
  have h26 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  exact c5822 h _x1 h20 _x4 _x6 h21 h25 h10 h17 h4 h27 h26 h24 h2 _x12 _x29
end A5.SevenCert
