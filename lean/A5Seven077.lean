import A5Seven076
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c16679 (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 1 4 := fun t => c128 h h2 _x3 _x17 h1 h0 t
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 2 6 := fun t => c692 h h2 _x3 _x17 h1 t _x20
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c16678 h t h9 _x20 _x6 h3 _x3 _x27 _x10 _x25 _x1
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c531 h _x27 h8 h7 t h12 h6
  have h14 : ¬ p true 2 3 := fun t => c171 h _x27 h8 h4 h12 t h10
  have h15 : ¬ p true 0 2 := fun t => c173 h t h8 h4 h12 h6 h10
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h19 : ¬ p false 1 3 := fun t => c108 h h2 _x3 t h0 h1 h16
  have h20 : ¬ p false 5 6 := fun t => c628 h h2 h18 h17 _x17 t _x20
  exact c1370 h _x1 h19 h3 _x10 _x6 h9 h5 h20
theorem c16680 (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16679 h t _x6 _x3 _x17 _x27 _x10 _x25 _x1
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 1 4 := fun t => c128 h h3 _x3 _x17 h2 h0 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c138 h h10 h3 _x16 t h0 h2
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1368 h _x1 h11 h4 _x10 _x6 h6 h1 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c1371 h _x1 h11 h4 _x10 _x6 t h6 h1)
  have h14 : ¬ p false 0 2 := fun t => c666 h h3 t h13 h12 _x17 _x16
  have h15 : ¬ p false 2 4 := fun t => c696 h h3 _x3 _x17 h12 h13 t
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  exact c211 h _x27 h16 h17 h5 h8 h7
theorem c16681 (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 1 4 := fun t => c128 h h2 _x3 _x17 h1 h0 t
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 4 6 := fun t => c16679 h t _x6 _x3 _x17 _x27 _x10 _x25 _x1
  have h10 : ¬ p false 3 4 := fun t => c16680 h t _x6 _x3 _x17 _x27 _x10 _x25 _x1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c531 h _x27 h8 h7 t h11 h6
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c108 h h2 _x3 t h0 h1 h13
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c1368 h _x1 h14 h3 _x10 _x6 h5 h9 t)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c1371 h _x1 h14 h3 _x10 _x6 t h5 h9)
  have h17 : ¬ p false 2 3 := fun t => c680 h h2 _x3 t h16 h15 h13
  have h18 : ¬ p false 2 4 := fun t => c696 h h2 _x3 _x17 h15 h16 t
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  exact c167 h _x27 h8 h4 h20 h19 h6
theorem c16682 (_x20 : p false 4 6) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 _x17 _x14 h0 t
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c15588 h _x20 _x4 _x14 _x3 _x6 _x27 t _x22 _x31 _x5
  have h4 : ¬ p false 2 4 := fun t => c690 h _x6 _x3 _x17 _x14 t _x20
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  exact c167 h _x27 _x22 h2 h6 h5 _x39
theorem c16683 (_x16 : p false 3 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c16681 h t _x3 _x17 _x27 _x10 _x25 _x1)
  have h11 : ¬ p false 4 6 := fun t => c16682 h t h10 _x3 _x17 _x27 h9 h7 h4 h3 h2 h1
  have h12 : ¬ p false 1 4 := fun t => c128 h h2 _x3 _x17 h3 h0 t
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p false 1 3 := fun t => c138 h h7 h2 _x16 t h0 h3
  have h15 : ¬ p false 2 6 := fun t => c718 h h10 h2 _x16 _x17 h3 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c1367 h _x1 h14 h12 _x10 h15 h8 h11 t)
  have h17 : ¬ p false 2 4 := fun t => c682 h h10 _x3 _x16 t h3 h16
  have h18 : ¬ p false 2 3 := fun t => c714 h h10 h2 _x16 t h3 h16
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  exact c167 h _x27 h1 h13 h19 h20 h9
theorem c16684 (_x15 : ¬ p false 2 6) (_x8 : ¬ p false 1 3) (_x37 : p true 3 4) (_x20 : ¬ p false 4 6) (_x6 : p false 0 6) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x27 : p true 0 6) (_x18 : ¬ p false 3 6) (_x29 : p true 1 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : ¬ p true 4 5 := fun t => c531 h _x27 h0 h1 t _x37 h2
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c1367 h _x1 _x8 _x9 _x10 _x15 _x18 _x20 t)
  have h8 : ¬ p true 2 4 := fun t => c159 h _x27 h0 _x29 _x37 t h6
  have h9 : ¬ p true 2 3 := fun t => c171 h _x27 h0 h5 _x37 t h6
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  exact c670 h _x6 _x3 h11 h10 h4 h7
theorem c16685 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 1 4 := fun t => c128 h h8 _x3 _x17 h7 h0 t
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c16681 h t _x3 _x17 _x27 _x10 _x25 _x1)
  have h13 : ¬ p false 4 6 := fun t => c16682 h t h12 _x3 _x17 _x27 h2 h5 h6 h7 h8 h9
  have h14 : ¬ p false 3 4 := fun t => c16683 h t _x3 _x17 _x27 _x10 _x25 _x1
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c531 h _x27 h9 h6 t h15 h2
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c108 h h8 _x3 t h0 h7 h17
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c16684 h t h18 h15 h13 h12 h10 _x3 _x27 h1 h3 _x10 _x1)
  have h20 : ¬ p false 2 3 := fun t => c724 h h12 h8 h17 _x17 t h19
  have h21 : ¬ p false 2 4 := fun t => c694 h h12 _x3 _x17 h17 t h19
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h21 t)
  exact c167 h _x27 h9 h11 h23 h22 h2
theorem c16686 (_x9 : p false 1 4) (_x36 : p true 2 6) (_x16 : p false 3 4) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 5 := fun t => c351 h _x27 _x24 _x29 _x31 t _x36
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 0 2 := fun t => c74 h h3 t h0 _x9 _x16 _x17
  have h6 : ¬ p false 2 3 := fun t => c130 h h3 h4 _x9 h0 t _x17
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h9 : ¬ p true 3 5 := fun t => c341 h _x24 h7 _x36 _x32 _x31 t
  have h10 : ¬ p true 5 6 := fun t => c323 h _x27 h7 h8 _x29 _x31 t
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c6830 h h1 _x25 _x36 h9 _x22 t h7 h10 _x27 _x29)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c15636 h _x25 t _x36 h9 h1 _x39 h10 h7 _x27 h8 _x22 _x29)
  exact c231 h _x27 _x24 _x29 h11 h12 _x36
theorem c16687 (_x23 : p true 0 2) (_x34 : ¬ p true 2 4) (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 5 6 := fun t => c345 h _x24 _x23 _x36 t _x31 _x29
  have h2 : ¬ p true 4 6 := fun t => c225 h _x24 _x23 _x36 t _x30 _x29
  exact c14384 h _x34 _x30 _x36 _x39 h0 _x23 _x25 h2 _x22 h1 _x35
theorem c16688 (_x15 : ¬ p false 2 6) (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 1 3 := fun t => c138 h h3 h5 h6 t h0 h4
  have h8 : ¬ p false 1 6 := fun t => c486 h h3 h5 _x20 t h0 h4
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c16685 h t _x17 _x27 _x10 _x25 _x1
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h17 : ¬ p true 2 5 := fun t => c351 h _x27 h11 h1 h14 t h16
  have h18 : ¬ p false 1 4 := fun t => c16686 h t h16 h6 h9 h11 _x17 _x27 h13 h1 h14 _x25 h15
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c1370 h _x1 h7 h18 _x10 _x6 _x15 h12 t)
  have h21 : ¬ p true 2 4 := fun t => c231 h _x27 h11 h1 h19 t h16
  have h22 : ¬ p true 0 2 := fun t => c16687 h t h21 h19 h17 h16 h11 h13 h1 h14 _x25 h15
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h22)
  have h24 : ¬ p false 2 3 := fun t => c624 h h3 h23 t h6 _x20 h20
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 3 5 := fun t => c291 h _x27 h15 h14 t h25 h16
  have h27 : ¬ p true 5 6 := fun t => c295 h h11 h15 h14 t h16 h25
  have h28 : ¬ p true 4 6 := fun t => c175 h h11 h15 h19 t h16 h25
  exact c14018 h h19 h28 h27 h17 h2 h25 h9 h26 h11 h16 _x27 _x37
theorem c16689 (_x37 : ¬ p true 3 4) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 1 6 := fun t => c486 h h4 h5 _x20 t h0 h1
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c16688 h t _x37 _x20 _x6 _x17 _x27 _x10 _x25 _x1)
  have h14 : ¬ p false 2 3 := fun t => c726 h h4 h5 _x20 h13 t _x17
  have h15 : ¬ p false 0 2 := fun t => c662 h h4 t h13 _x20 h12 _x17
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : ¬ p true 3 5 := fun t => c327 h _x27 h17 h16 t h10 h7
  have h19 : ¬ p true 5 6 := fun t => c323 h _x27 h17 h16 h2 h10 t
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 1 4 := fun t => c786 h t h0 h13 h20 _x17 h12
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h23 : ¬ p true 2 4 := fun t => c211 h _x27 h17 t h22 h2 h9
  have h24 : ¬ p true 4 6 := fun t => c203 h _x27 h17 h16 h2 h22 t
  exact c15792 h h18 h23 _x37 h19 h24 _x25 h9 h16 h11 _x27 h3
theorem c16690 (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 1 3 := fun t => c138 h h3 h5 _x16 t h0 h4
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16689 h t _x20 _x6 _x17 _x27 _x10 _x25 _x1)
  have h8 : ¬ p false 1 6 := fun t => c486 h h3 h5 _x20 t h0 h4
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c16685 h t _x17 _x27 _x10 _x25 _x1
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h17 : ¬ p false 1 4 := fun t => c16686 h t h16 _x16 h9 h11 _x17 _x27 h13 h1 h14 _x25 h15
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1370 h _x1 h6 h17 _x10 _x6 _x15 h12 t)
  have h20 : ¬ p true 2 3 := fun t => c171 h _x27 h15 h18 h7 t h16
  have h21 : ¬ p true 0 2 := fun t => c173 h t h15 h18 h7 h13 h16
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  exact c628 h h5 h23 h22 _x17 h19 _x20
theorem c16691 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16689 h t _x20 _x6 _x17 _x27 _x10 _x25 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 1 6 := fun t => c486 h h5 h6 _x20 t h0 h2
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 0 3 := fun t => c16685 h t _x17 _x27 _x10 _x25 _x1
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c16690 h t _x16 _x20 _x6 _x17 _x27 _x10 _x25 _x1)
  have h14 : ¬ p false 2 3 := fun t => c726 h h5 h6 _x20 h13 t _x17
  have h15 : ¬ p false 0 2 := fun t => c662 h h5 t h13 _x20 _x16 _x17
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : ¬ p true 3 5 := fun t => c327 h _x27 h17 h16 t h11 h8
  have h19 : ¬ p true 4 6 := fun t => c189 h h17 h12 h8 t h1 h16
  have h20 : ¬ p true 1 4 := fun t => c207 h _x27 h17 h16 h1 t h8
  have h21 : ¬ p true 2 4 := fun t => c215 h _x27 h17 t h1 h3 h8
  have h22 : ¬ p true 5 6 := fun t => c323 h _x27 h17 h16 h3 h11 t
  exact c15813 h h18 h20 h21 h22 h19 h8 _x25 h16 h10 _x27 h4
theorem c16692 (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x37 : p true 3 4) (_x11 : ¬ p false 1 6) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 _x37 t h4
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c134 h h3 h1 h6 h0 t _x17
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 2 5 := fun t => c351 h _x27 h8 _x29 _x31 t h4
  have h10 : ¬ p false 2 3 := fun t => c130 h h3 h1 _x9 h0 t _x17
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1735 h _x3 h7 h10 _x16 _x6 _x11 _x15 t)
  have h13 : ¬ p true 3 5 := fun t => c291 h _x27 _x22 _x31 t h11 h4
  have h14 : ¬ p true 1 4 := fun t => c171 h _x27 _x22 t _x37 h11 h4
  have h15 : ¬ p true 5 6 := fun t => c295 h h8 _x22 _x31 t h4 h11
  have h16 : ¬ p false 0 2 := fun t => c432 h h3 t h0 _x9 _x20 h12
  have h17 : ¬ p true 0 2 := fun t => c6830 h h9 _x25 h4 h13 _x22 h14 t h15 _x27 _x29
  exact c2 h h16 h17
theorem c16693 (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c16691 h t _x20 _x6 _x17 _x27 _x10 _x25 _x1
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16689 h t _x20 _x6 _x17 _x27 _x10 _x25 _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 1 6 := fun t => c486 h h6 h7 _x20 t h0 h3
  have h9 : ¬ p false 0 3 := fun t => c16685 h t _x17 _x27 _x10 _x25 _x1
  have h10 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h15 : ¬ p true 2 4 := fun t => c159 h _x27 h13 h4 h2 t h14
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c134 h h6 h7 h16 h0 t _x17
  have h18 : ¬ p false 1 4 := fun t => c16692 h t _x15 h1 h2 h8 _x20 _x6 h9 _x17 _x27 h4 h12 _x25 h13
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c1370 h _x1 h17 h18 _x10 _x6 _x15 h10 t)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c1220 h _x1 h18 _x10 h8 h9 t h1 h10)
  have h22 : ¬ p true 0 2 := fun t => c173 h t h13 h19 h2 h11 h14
  have h23 : ¬ p false 0 2 := fun t => c628 h h7 t h21 _x17 h20 _x20
  exact c2 h h23 h22
theorem c16694 (_x20 : p false 4 6) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c16685 h t _x17 _x27 _x10 _x25 _x1
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 1 6 := fun t => c486 h h7 h10 _x20 t h0 h9
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16689 h t _x20 _x6 _x17 _x27 _x10 _x25 _x1)
  have h14 : ¬ p true 4 5 := fun t => c531 h _x27 h11 h8 t h13 h4
  have h15 : ¬ p false 3 4 := fun t => c16691 h t _x20 _x6 _x17 _x27 _x10 _x25 _x1
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c16693 h t _x20 _x6 _x17 _x27 _x10 _x25 _x1)
  have h17 : ¬ p false 2 3 := fun t => c726 h h7 h10 _x20 h16 t _x17
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c1220 h _x1 t _x10 h12 h1 h17 h15 h3)
  have h20 : ¬ p true 2 5 := fun t => c287 h _x27 h11 h8 t h18 h4
  have h21 : ¬ p false 5 6 := fun t => c468 h h7 h10 h19 h0 h16 t
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : ¬ p true 0 2 := fun t => c323 h _x27 t h18 h5 h8 h22
  have h24 : ¬ p true 4 6 := fun t => c537 h h2 h11 h8 h22 t h13
  have h25 : ¬ p true 1 4 := fun t => c563 h _x27 h2 h13 t h8 h22
  have h26 : ¬ p true 1 2 := fun t => c355 h _x27 h2 h18 t h8 h22
  have h27 : ¬ p true 2 6 := fun t => c295 h h2 h11 h8 h22 t h18
  exact c1499 h h23 h26 h20 h27 _x25 h25 h14 h24
theorem c16695 (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 1 3 := fun t => c138 h h3 h5 _x16 t h0 h4
  have h7 : ¬ p false 4 6 := fun t => c16694 h t _x6 _x17 _x27 _x10 _x25 _x1
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 0 3 := fun t => c16685 h t _x17 _x27 _x10 _x25 _x1
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c1371 h _x1 h6 t _x10 _x6 _x15 h11 h7)
  have h17 : ¬ p true 2 5 := fun t => c351 h _x27 h10 h1 h13 t h15
  have h18 : ¬ p false 0 2 := fun t => c74 h h3 t h0 h16 _x16 _x17
  have h19 : ¬ p false 2 3 := fun t => c130 h h3 h5 h16 h0 t _x17
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : ¬ p true 3 5 := fun t => c293 h h20 h14 h13 t h12 h15
  have h23 : ¬ p true 5 6 := fun t => c323 h _x27 h20 h21 h1 h13 t
  have h24 : ¬ p true 1 4 := fun t => c225 h h10 h20 h15 h8 t h1
  exact c6830 h h17 _x25 h15 h22 h14 h24 h20 h23 _x27 h1
theorem c16696 (_x9 : p false 1 4) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 2 := fun t => c74 h h2 t h0 _x9 _x16 _x17
  have h4 : ¬ p false 2 3 := fun t => c130 h h2 _x4 _x9 h0 t _x17
  have h5 : ¬ p false 5 6 := fun t => c468 h h2 _x4 _x9 h0 _x15 t
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  exact c323 h _x27 h6 h7 _x29 _x31 h8
theorem c16697 (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16694 h t _x6 _x17 _x27 _x10 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : ¬ p false 1 3 := fun t => c138 h h6 h9 _x16 t h0 h8
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c16695 h t _x16 _x6 _x17 _x27 _x10 _x25 _x1)
  have h12 : ¬ p false 1 4 := fun t => c16696 h t h11 _x16 _x17 _x27 h4 h7 h9
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1368 h _x1 h10 h12 _x10 _x6 h3 h1 t)
  have h15 : ¬ p false 0 2 := fun t => c666 h h9 t h11 h14 _x17 _x16
  have h16 : ¬ p false 2 3 := fun t => c716 h h6 h9 _x16 t h11 h14
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  exact c203 h _x27 h17 h18 h4 h13 h2
theorem c16698 (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x18 : ¬ p false 3 6) (_x29 : p true 1 3) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : ¬ p true 5 6 := fun t => c537 h h1 h2 h4 t h3 h5
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : ¬ p true 2 4 := fun t => c159 h _x27 h2 _x29 h5 t h10
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c134 h h9 _x4 h12 h0 t _x17
  have h14 : ¬ p false 1 6 := fun t => c476 h h9 _x4 h12 h0 t h7
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c1371 h _x1 h13 t _x10 _x6 _x15 _x18 _x20)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c1736 h _x3 h13 t _x16 _x6 h14 _x15 _x20)
  exact c130 h h9 _x4 h15 h0 h16 _x17
theorem c16699 (_x36 : p true 2 6) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x29 : p true 1 3) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 _x37 t _x36
  have h2 : ¬ p true 1 2 := fun t => c153 h _x24 _x22 t _x36 _x41 _x37
  exact c1558 h _x23 h2 _x33 h1 h0 _x38 _x40 _x42
theorem c16700 (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 2 6 := fun t => c16699 h t _x33 _x23 _x42 _x38 _x37 _x40 _x41 _x24 _x27 _x29 _x22
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c1543 h _x23 _x33 t h1 h0 _x38 _x40 _x42)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c1553 h _x23 t _x33 h1 h0 _x38 _x40 _x42)
  exact c147 h _x27 _x22 h3 h2 _x37 _x39
theorem c16701 (_x23 : ¬ p true 0 2) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c16700 h t _x23 _x42 _x38 _x37 _x40 _x41 _x24 _x27 _x39 _x29 _x22)
  have h2 : ¬ p true 2 6 := fun t => c175 h _x24 _x22 _x30 _x41 t h1
  have h3 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 _x29 h1 t _x41
  have h4 : ¬ p true 1 2 := fun t => c143 h _x27 _x22 t h1 _x37 _x41
  exact c1548 h _x23 h4 h3 h2 h0 _x38 _x40 _x42
theorem c16702 (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c16685 h t _x17 _x27 _x10 _x25 _x1
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 4 6 := fun t => c16694 h t _x6 _x17 _x27 _x10 _x25 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c555 h _x27 h2 h5 h8 t h12
  have h14 : ¬ p false 3 4 := fun t => c16697 h t _x6 _x17 _x27 _x10 _x25 _x1
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c527 h _x27 h10 h8 t h15 h12
  have h17 : ¬ p true 5 6 := fun t => c537 h h2 h10 h8 t h12 h15
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c16698 h t h14 h11 _x6 h1 _x17 _x27 h3 h5 _x10 h9 _x1)
  have h20 : ¬ p false 1 4 := fun t => c468 h h7 h9 t h0 h19 h18
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c16701 h t h21 h17 h16 h15 h13 h12 h2 _x27 h4 h5 h10)
  have h23 : ¬ p true 2 6 := fun t => c161 h h22 h10 h5 h15 h12 t
  have h24 : ¬ p true 2 4 := fun t => c165 h h22 h10 h5 h4 h12 t
  have h25 : ¬ p true 1 2 := fun t => c197 h h2 h22 t h21 h12 h4
  have h26 : ¬ p true 2 3 := fun t => c203 h _x27 h22 t h5 h21 h12
  exact c1538 h h25 h26 h24 h23 h6 h16 h13 h17
theorem c16703 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x6 : p false 0 6) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x31 : p true 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 4 := fun t => c494 h _x6 h2 _x14 h0 t _x20
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 2 3 := fun t => c730 h _x6 h2 _x14 t _x16 _x20
  have h6 : ¬ p false 2 6 := fun t => c718 h _x6 _x4 _x16 _x17 _x14 t
  have h7 : ¬ p false 0 2 := fun t => c646 h _x6 t _x14 _x17 _x16 _x20
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h11 : ¬ p true 2 5 := fun t => c287 h _x27 _x22 _x31 t h8 _x39
  have h12 : ¬ p true 5 6 := fun t => c295 h _x24 _x22 _x31 t h9 h8
  have h13 : ¬ p true 2 4 := fun t => c167 h _x27 _x22 h4 t h8 _x39
  have h14 : ¬ p true 4 6 := fun t => c175 h _x24 _x22 h4 t h9 h8
  exact c10738 h h10 h12 h11 h9 _x31 _x39 h14 h4 _x22 h13 _x29
theorem c16704 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c16702 h t _x17 _x27 _x10 _x25 _x1)
  have h2 : ¬ p false 0 3 := fun t => c16685 h t _x17 _x27 _x10 _x25 _x1
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p false 1 6 := fun t => c486 h h8 h11 _x20 t h0 h10
  have h14 : ¬ p false 1 4 := fun t => c494 h h1 h8 h10 h0 t _x20
  have h15 : ¬ p false 3 4 := fun t => c16703 h t _x20 h1 h3 _x17 _x27 h5 h6 h9 h10 h11 h12
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c1220 h _x1 h14 _x10 h13 h2 t h15 h4)
  have h18 : ¬ p false 2 6 := fun t => c726 h h8 h11 _x20 t h17 _x17
  have h19 : ¬ p false 2 4 := fun t => c734 h h1 h8 _x17 h17 t _x20
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  exact c159 h _x27 h12 h6 h16 h21 h20
theorem c16705 (_x16 : p false 3 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c16702 h t _x17 _x27 _x10 _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : ¬ p false 0 3 := fun t => c16685 h t _x17 _x27 _x10 _x25 _x1
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h8 : ¬ p false 4 6 := fun t => c16704 h t _x17 _x27 _x10 _x25 _x1
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c555 h _x27 h5 h7 h6 t h9
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c484 h h1 h2 h11 h3 h0 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h19 : ¬ p false 1 3 := fun t => c138 h h17 h2 _x16 t h0 h3
  have h20 : ¬ p false 2 6 := fun t => c718 h h1 h2 _x16 _x17 h3 t
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h22 : ¬ p false 1 4 := fun t => c16686 h t h21 _x16 h13 h5 _x17 _x27 h15 h7 h6 _x25 h18
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c1367 h _x1 h19 h22 _x10 h20 h14 h8 t)
  have h25 : ¬ p true 2 3 := fun t => c175 h h5 h18 h23 h9 h21 t
  have h26 : ¬ p false 2 3 := fun t => c714 h h1 h2 _x16 t h3 h24
  exact c12 h h26 h25
theorem c16706 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 3 := fun t => c16685 h t _x17 _x27 _x10 _x25 _x1
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c16702 h t _x17 _x27 _x10 _x25 _x1)
  have h11 : ¬ p false 4 6 := fun t => c16704 h t _x17 _x27 _x10 _x25 _x1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c555 h _x27 h9 h3 h4 t h12
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c484 h h10 h6 h14 h5 h0 t
  have h16 : ¬ p false 3 4 := fun t => c16705 h t _x17 _x27 _x10 _x25 _x1
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p false 1 4 := fun t => c16590 h t h12 h17 h10 _x17 h4 h5 h6 h7
  have h19 : ¬ p true 3 5 := fun t => c527 h _x27 h7 h4 t h17 h12
  have h20 : ¬ p true 5 6 := fun t => c537 h h9 h7 h4 t h12 h17
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c1220 h _x1 h18 _x10 h15 h8 t h16 h1)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c16701 h t h21 h20 h19 h17 h13 h12 h9 _x27 h2 h3 h7)
  have h25 : ¬ p false 2 4 := fun t => c706 h h10 h6 t h22 _x17 h23
  have h26 : ¬ p true 2 4 := fun t => c165 h h24 h7 h3 h2 h12 t
  exact c13 h h25 h26
theorem c16707 (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 3 5 := fun t => c16706 h t _x27 _x10 _x25 _x1
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h10 t h3)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c13060 h h2 t h3 _x1 h10)
  have h14 : ¬ p false 4 6 := fun t => c494 h h12 h5 h7 h0 h13 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c527 h _x27 h9 h6 h11 t h15
  have h17 : ¬ p true 4 5 := fun t => c507 h _x27 h9 h3 h11 t h15
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : ¬ p false 0 3 := fun t => c122 h h5 t h18 h13 h0 h7
  have h21 : ¬ p false 1 6 := fun t => c484 h h12 h8 h19 h7 h0 t
  have h22 : ¬ p false 2 6 := fun t => c498 h h12 h5 h19 h13 h0 t
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h26 : ¬ p true 1 4 := fun t => c571 h _x27 h23 h11 h6 t h15
  have h27 : ¬ p true 1 2 := fun t => c363 h _x27 h23 h11 h6 t h25
  exact c16605 h h25 h27 h17 h26 h24 h23 h2 h16 _x27 h11 h6 _x25 h9
theorem c16708 (_x10 : ¬ p false 1 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c16655 h t _x10 _x25 _x1)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c16677 h t _x10 _x25 _x1
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 0 6 := fun t => c16707 h t _x10 _x25 _x1
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h9)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h9 h4)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t h9 h4
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h9 h4)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h9 h4)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h9 h4)
  have h16 : ¬ p false 1 6 := fun t => c364 h h10 h14 h11 h1 h0 t
  have h17 : ¬ p true 2 6 := fun t => c819 h h3 h4 h8 t h15 h13
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : ¬ p true 2 3 := fun t => c859 h h18 h3 h13 h15 t h8
  have h21 : ¬ p false 3 4 := fun t => c718 h h10 h2 t h11 h1 h19
  have h22 : ¬ p false 4 6 := fun t => c692 h h2 h14 h11 h1 h19 t
  have h23 : ¬ p false 1 3 := fun t => c378 h h10 h6 h11 t h0 h19
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c1267 h _x1 h23 _x10 h16 h12 h21 t h22)
  exact c724 h h10 h2 h25 h11 h24 h19
theorem c16709 (_x16 : p false 3 4) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 5 := fun t => c138 h t h3 _x16 _x8 h0 h2
  have h6 : ¬ p false 0 2 := fun t => c98 h h3 t h2 h1 _x8 _x16
  have h7 : ¬ p false 2 6 := fun t => c808 h h1 _x8 _x16 _x20 t h2
  have h8 : ¬ p false 5 6 := fun t => c776 h _x8 h0 h2 t _x20 _x16
  have h9 : ¬ p false 1 6 := fun t => c766 h t h0 h2 _x17 _x16 _x20
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h11 : ¬ p false 2 4 := fun t => c16147 h t h9 _x20 _x17 h1 h6 _x8 h7 h3 _x1
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h16 : ¬ p true 4 5 := fun t => c419 h h10 h4 h14 h12 h15 t
  have h17 : ¬ p true 1 4 := fun t => c397 h h10 h4 t h15 h12 h13
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p false 3 6 := fun t => c772 h _x8 h0 h2 h18 _x20 t
  exact c16528 h h19 h9 h8 h5 h20 h7 _x17 _x8 _x25 _x1
theorem c16710 (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c16709 h t _x20 _x8 _x17 _x25 _x1
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 0 5 := fun t => c608 h t h4 _x20 _x18 _x8 h2
  have h6 : ¬ p false 2 4 := fun t => c762 h h2 h0 t _x20 _x18 _x17
  have h7 : ¬ p false 4 5 := fun t => c772 h _x8 h0 h3 t _x20 _x18
  have h8 : ¬ p false 0 2 := fun t => c648 h h4 t h3 _x17 _x18 _x20
  have h9 : ¬ p false 1 4 := fun t => c768 h t h0 h3 _x17 _x18 _x20
  exact c1026 h _x1 h8 h5 _x6 h9 h6 h1 h7
theorem c16711 (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 3 4 := fun t => c16709 h t _x20 h4 _x17 _x25 _x1
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 3 := fun t => c128 h h8 t _x17 h7 h0 _x9
  have h11 : ¬ p false 0 2 := fun t => c102 h h8 t h7 _x17 h4 _x9
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c16532 h t _x5 _x9 h12 h6 _x18 _x20 _x15 _x17 h4 _x25 _x1)
  have h15 : ¬ p true 4 5 := fun t => c659 h h1 h13 h2 h3 h6 t
  have h16 : ¬ p false 2 4 := fun t => c810 h h14 h4 _x17 h7 t _x20
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c147 h _x27 h9 t h17 h6 h3
  have h19 : ¬ p true 3 5 := fun t => c737 h _x27 h1 t h6 h17 h2
  have h20 : ¬ p true 2 5 := fun t => c733 h _x27 h1 t h17 h6 h3
  exact c16533 h _x5 h18 h19 h15 h6 _x18 _x20 h20 _x15 _x17 _x29 _x25 _x1
theorem c16712 (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 3 4 := fun t => c16709 h t _x20 h3 _x17 _x25 _x1
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p false 1 4 := fun t => c16711 h t _x5 _x15 _x18 _x20 _x29 _x17 _x27 _x25 _x1
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c517 h h9 h8 h11 h5 h2 t
  have h13 : ¬ p true 0 2 := fun t => c173 h t h8 h11 h5 h2 h1
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  exact c436 h h7 h15 h0 h6 h14 _x20
theorem c16713 (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 6 := fun t => c16710 h t _x6 _x20 h1 _x17 _x25 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c16709 h t _x20 h1 _x17 _x25 _x1
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c16712 h t _x15 h2 _x20 _x29 _x17 _x27 _x25 _x1)
  have h11 : ¬ p false 2 4 := fun t => c134 h h10 h7 t h0 h1 _x17
  have h12 : ¬ p false 1 6 := fun t => c486 h h10 h7 _x20 t h0 h6
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : ¬ p true 0 2 := fun t => c185 h t h8 h14 h3 h5 h13
  have h16 : ¬ p true 0 3 := fun t => c181 h t h8 h14 h9 h13 h5
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : ¬ p false 1 4 := fun t => c102 h h7 h17 h6 _x17 h1 t
  have h20 : ¬ p false 4 5 := fun t => c72 h h7 h17 h0 h1 _x17 t
  exact c2022 h h2 h4 h20 h19 h12 h11 _x6 h1 h18 h10 h0
theorem c16714 (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 4 := fun t => c16709 h t _x20 h1 _x17 _x25 _x1
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 3 6 := fun t => c16710 h t _x6 _x20 h1 _x17 _x25 _x1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c16713 h t _x6 _x20 _x29 _x17 _x27 _x25 _x1)
  have h9 : ¬ p false 0 3 := fun t => c692 h h5 t _x17 h4 h8 _x20
  have h10 : ¬ p false 4 5 := fun t => c784 h h1 h0 h8 _x20 t _x17
  have h11 : ¬ p false 1 4 := fun t => c812 h t h1 _x17 h4 h8 _x20
  have h12 : ¬ p false 0 5 := fun t => c488 h t h5 _x20 h8 h0 h3
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c1021 h _x1 h9 h12 _x6 h11 t h2 h10)
  have h17 : p true 0 5 := Classical.byContradiction (fun t => c5 h h12 t)
  have h18 : ¬ p true 1 6 := fun t => c579 h h17 h13 h7 t h15 h14
  have h19 : ¬ p false 1 6 := fun t => c810 h t h1 _x17 h4 h16 _x20
  exact c11 h h19 h18
theorem c16715 (_x20 : p false 4 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 3 4 := fun t => c16709 h t _x20 h1 _x17 _x25 _x1
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c16714 h t _x20 _x29 _x17 _x27 _x25 _x1)
  have h7 : ¬ p false 2 6 := fun t => c16586 h _x20 h6 t _x17 h1 _x25 _x1
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c16543 h _x20 t h6 h8 _x17 h1 _x25 _x1
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c16712 h t h7 h9 _x20 _x29 _x17 _x27 _x25 _x1)
  have h11 : ¬ p false 2 4 := fun t => c134 h h10 h4 t h0 h1 _x17
  have h12 : ¬ p false 1 6 := fun t => c486 h h10 h4 _x20 t h0 h3
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h14 : ¬ p false 0 2 := fun t => c11889 h h4 h2 h9 h5 h3 t _x20 h0 h11 h6 h10
  exact c16253 h _x20 h6 h14 h13 h12 h2 h1 h7 h4 _x1
theorem c16716 (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x31 : ¬ p true 1 5) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 0 3 := fun t => c128 h h7 t _x17 h6 h0 _x9
  have h10 : ¬ p false 5 6 := fun t => c774 h _x9 h0 h6 t _x18 _x16
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1129 h _x1 _x2 h9 _x5 t _x15 _x20 h10)
  have h14 : ¬ p false 2 4 := fun t => c852 h h13 h5 h6 t _x16 _x18
  have h15 : ¬ p false 4 5 := fun t => c770 h h13 h0 h6 t _x16 _x18
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : ¬ p true 2 3 := fun t => c673 h h3 h11 t h16 h4 h12
  have h19 : ¬ p true 3 5 := fun t => c645 h h11 h2 h16 h4 h12 t
  have h20 : ¬ p true 3 4 := fun t => c685 h h3 h11 t h16 h1 h12
  have h21 : ¬ p true 1 4 := fun t => c397 h h3 h8 t h16 h1 h12
  have h22 : ¬ p true 1 2 := fun t => c385 h h3 h8 t h16 h4 h12
  have h23 : ¬ p true 3 6 := fun t => c699 h h3 h11 t h1 h16 h17
  have h24 : ¬ p true 1 6 := fun t => c419 h h3 h8 t h1 h16 h17
  exact c1237 h h22 h21 _x31 h24 h18 h20 h19 h23
theorem c16717 (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : ¬ p false 0 2 := fun t => c98 h h1 t h2 h3 _x8 _x16
  have h5 : ¬ p false 0 5 := fun t => c138 h t h1 _x16 _x8 h0 h2
  have h6 : ¬ p false 2 4 := fun t => c126 h h1 _x3 _x17 h3 h0 t
  have h7 : ¬ p false 4 5 := fun t => c108 h h1 _x3 _x8 h0 h2 t
  exact c1024 h _x1 h4 h5 _x6 _x9 h6 h7 _x20
theorem c16718 (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x15 : ¬ p false 2 6) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : ¬ p false 5 6 := fun t => c756 h h1 h0 _x13 _x16 _x18 t
  have h4 : ¬ p false 1 6 := fun t => c852 h t h1 h2 _x13 _x16 _x18
  exact c1129 h _x1 _x2 _x3 _x5 h4 _x15 _x20 h3
theorem c16719 (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 0 5 := fun t => c138 h t h3 _x16 h1 h0 h2
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h4 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h7 : ¬ p false 0 2 := fun t => c98 h h3 t h2 h6 h1 _x16
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p true 1 5 := fun t => c16591 h _x17 _x29 t _x25 _x1
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p false 1 4 := fun t => c16716 h t _x15 h7 h4 _x16 _x18 _x20 h9 _x17 _x25 _x1
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c403 h h5 h10 h13 h8 h11 t
  have h15 : ¬ p false 0 3 := fun t => c16717 h t h12 _x16 _x6 _x20 h1 _x17 _x25 _x1
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c175 h h16 h10 h13 h8 h11 t
  have h18 : ¬ p false 2 4 := fun t => c16718 h t h15 _x15 h7 h4 _x16 _x18 _x20 _x25 _x1
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1014 h h7 h15 h4 _x6 h12 h18 t _x20)
  have h21 : ¬ p true 5 6 := fun t => c397 h h5 h10 h13 h19 h11 t
  have h22 : ¬ p true 3 6 := fun t => c169 h h16 h10 h13 h19 h11 t
  have h23 : ¬ p false 1 6 := fun t => c770 h t h0 h2 h20 _x16 _x18
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h25 : ¬ p true 3 4 := fun t => c181 h h16 h10 h24 h11 h19 t
  have h26 : ¬ p true 4 5 := fun t => c419 h h5 h10 h24 h11 h19 t
  exact c1687 h _x29 h17 h25 h22 h9 h14 h26 h21
theorem c16720 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 0 5 := fun t => c138 h t h5 _x16 h2 h0 h4
  have h8 : ¬ p false 0 2 := fun t => c98 h h5 t h4 h3 h2 _x16
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c16719 h t _x16 _x18 _x6 _x20 _x29 _x17 _x25 _x1)
  have h12 : ¬ p false 4 5 := fun t => c778 h h3 h0 h11 _x18 _x16 t
  have h13 : ¬ p false 1 4 := fun t => c840 h h3 t _x16 _x18 h11 h4
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c1024 h _x1 h8 h7 _x6 h13 t h12 _x20)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h17 : ¬ p false 0 3 := fun t => c16717 h t h13 _x16 _x6 _x20 h2 _x17 _x25 _x1
  have h18 : ¬ p true 2 5 := fun t => c16463 h h15 _x17 _x18 _x20 h3 h2 h11 t h5 _x1
  have h19 : ¬ p false 5 6 := fun t => c756 h h3 h0 h15 _x16 _x18 t
  have h20 : ¬ p false 1 6 := fun t => c856 h t h3 _x17 _x16 h15 h11
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h24 : ¬ p true 3 4 := fun t => c565 h h9 h21 t h16 h23 h22
  have h25 : ¬ p true 2 4 := fun t => c445 h h9 h10 t h16 h23 h22
  have h26 : ¬ p true 3 5 := fun t => c525 h h21 h6 h16 h1 h22 t
  have h27 : ¬ p true 3 6 := fun t => c521 h h21 h6 h16 h14 h22 t
  have h28 : ¬ p true 1 2 := fun t => c433 h h9 h10 t h16 h1 h22
  have h29 : ¬ p true 2 6 := fun t => c401 h h10 h6 h16 h14 h22 t
  exact c1437 h h28 h25 h18 h29 _x29 h24 h26 h27
theorem c16721 (_x13 : p false 2 4) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 1 6 := fun t => c758 h t h0 _x13 _x19 _x17 _x18
  exact c16165 h _x13 h3 _x17 _x19 h1 _x2 _x8 _x15 h2 _x1
theorem c16723 (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 5 6 := fun t => c824 h _x9 _x8 _x18 t _x14 _x13
  have h1 : ¬ p false 1 6 := fun t => c830 h t _x9 _x13 _x14 _x17 _x18
  exact c1129 h _x1 _x2 _x3 _x5 h1 _x15 _x20 h0
theorem c16724 (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h4 : ¬ p false 3 4 := fun t => c16720 h t _x18 _x6 h3 _x29 _x17 _x25 _x1
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 0 3 := fun t => c128 h h9 t _x17 h8 h0 _x9
  have h12 : ¬ p false 0 2 := fun t => c102 h h9 t h8 _x17 h7 _x9
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p true 1 2 := fun t => c153 h h13 h10 t h2 h6 h5
  have h16 : ¬ p true 2 5 := fun t => c689 h h1 h13 h5 h6 h2 t
  have h17 : ¬ p true 3 5 := fun t => c663 h h1 h14 h2 h6 h5 t
  have h18 : ¬ p false 2 4 := fun t => c16723 h t h12 h11 _x9 _x5 _x15 _x18 h3 h7 _x17 h8 _x1
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1022 h _x1 h12 _x5 _x6 h18 h4 t h3)
  have h21 : ¬ p true 5 6 := fun t => c685 h h1 h13 h5 h19 h2 t
  have h22 : ¬ p true 1 6 := fun t => c181 h h13 h10 t h2 h19 h5
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : ¬ p false 2 3 := fun t => c752 h _x9 h0 t _x18 h23 h20
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 4 5 := fun t => c741 h _x27 h1 t h5 h25 h2
  have h27 : ¬ p true 1 4 := fun t => c171 h _x27 h10 t h5 h25 h2
  exact c1337 h h15 _x29 h27 h22 h16 h17 h26 h21
theorem c16725 (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 2 4 := fun t => c126 h h4 _x3 _x17 h3 h0 t
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c1025 h _x1 t _x5 _x6 _x9 h6 _x16 _x20)
  have h9 : ¬ p true 5 6 := fun t => c397 h h2 h5 h1 h7 _x36 t
  have h10 : ¬ p false 5 6 := fun t => c316 h _x3 h8 h0 h3 t _x18
  exact c21 h h10 h9
theorem c16726 (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h2 : ¬ p false 3 4 := fun t => c16720 h t _x18 _x6 h1 _x29 _x17 _x25 _x1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 1 4 := fun t => c16724 h t _x5 _x15 _x18 _x6 _x29 _x17 _x27 _x25 _x1
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c171 h _x27 h7 h9 h3 t h0
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c16725 h t h8 _x5 h0 h2 _x18 _x6 h1 _x17 _x25 _x1
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c1020 h _x1 h12 _x5 _x6 h8 t h2 h1)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c1018 h _x1 h12 _x5 _x6 h8 h2 t h1)
  have h15 : ¬ p false 0 2 := fun t => c84 h h6 t h11 h4 h5 h14
  exact c16721 h h13 h14 h15 _x15 _x18 h4 _x17 _x25 _x1
theorem c16727 (_x9 : p false 1 4) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x41 : p true 4 6) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 3 := fun t => c128 h _x4 t _x17 _x14 h0 _x9
  have h2 : ¬ p false 1 6 := fun t => c592 h _x5 _x4 _x9 t _x18 _x17
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  exact c16248 h h3 _x5 _x41 _x34 h4 _x10 _x36 _x4 _x22
theorem c16728 (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : ¬ p true 1 5) (_x29 : ¬ p true 1 3) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 1 6 := fun t => c366 h _x5 _x3 _x18 t h0 _x14
  have h6 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 h4 h0 _x14 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c1815 h _x9 _x13 _x16 h6 _x6 h5 _x15 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : ¬ p true 0 3 := fun t => c181 h t _x22 h7 h2 h1 h3
  have h11 : ¬ p false 0 2 := fun t => c316 h _x3 t h0 _x10 h8 _x18
  have h12 : ¬ p true 0 5 := fun t => c419 h t _x22 h7 h2 h1 h9
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  exact c12359 h h7 _x31 h13 h12 h9 h1 h10 h3 _x22 _x41 _x29
theorem c16729 (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h2 : ¬ p false 3 4 := fun t => c16720 h t _x18 _x6 h1 _x29 _x17 _x25 _x1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h4 : ¬ p true 1 5 := fun t => c16591 h _x17 _x29 t _x25 _x1
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c16726 h t _x15 _x18 _x6 _x29 _x17 _x27 _x25 _x1)
  have h12 : ¬ p false 2 4 := fun t => c134 h h11 h8 t h0 h5 _x17
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p false 1 4 := fun t => c16727 h t h13 h11 h10 _x18 h3 _x17 h6 h7 h8 h9
  have h15 : ¬ p false 0 3 := fun t => c16728 h t h14 h12 h11 _x15 h2 _x18 _x6 h3 h4 _x29 h6 h7 h8 h9
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c1030 h _x1 t h15 _x6 h14 h12 h2 h1)
  have h18 : ¬ p true 1 6 := fun t => c16248 h h16 h11 h3 h13 t h6 h10 h8 h9
  have h19 : ¬ p false 1 6 := fun t => c318 h h11 h17 h0 t _x18 _x17
  exact c11 h h19 h18
theorem c16730 (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 0 3 := fun t => c128 h h3 t _x17 h2 h0 _x9
  have h5 : ¬ p false 2 4 := fun t => c832 h h1 _x9 t _x15 _x18 _x17
  have h6 : ¬ p false 4 5 := fun t => c780 h _x9 h0 _x15 _x18 _x17 t
  have h7 : ¬ p false 0 2 := fun t => c102 h h3 t h2 _x17 _x8 _x9
  exact c1032 h _x1 h7 h4 _x5 h5 _x16 h6 _x20
theorem c16731 (_x3 : p false 0 3) (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h3 : ¬ p false 3 4 := fun t => c16720 h t _x18 _x6 h2 _x29 _x17 _x25 _x1
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c16729 h t _x18 _x6 _x29 _x17 _x27 _x25 _x1)
  have h5 : ¬ p false 1 4 := fun t => c16730 h t _x5 h4 h3 _x18 h2 h1 _x17 _x25 _x1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h11 : ¬ p true 2 5 := fun t => c16468 h _x18 h10 h2 _x27 h9 h1 h4 t h8 _x1
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p false 2 4 := fun t => c126 h h8 _x3 _x17 h9 h0 t
  have h15 : ¬ p false 4 5 := fun t => c108 h h8 _x3 h1 h0 h12 t
  have h16 : ¬ p true 2 6 := fun t => c16725 h _x3 h5 _x5 t h3 _x18 _x6 h2 _x17 _x25 _x1
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c1025 h _x1 t _x5 _x6 h5 h14 h3 h2)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h20 : ¬ p false 5 6 := fun t => c316 h _x3 h18 h0 h9 t _x18
  have h21 : ¬ p false 1 6 := fun t => c340 h _x3 h18 h4 t h9 _x17
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h23 : ¬ p true 1 2 := fun t => c15101 h h20 h15 h14 h17 _x3 _x27 h6 h10 _x29 t
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h25 : ¬ p true 3 5 := fun t => c515 h _x27 h13 h6 h10 t h22
  have h26 : ¬ p true 0 2 := fun t => c445 h h7 t h17 h6 h24 h22
  have h27 : ¬ p true 3 6 := fun t => c517 h h7 h13 h6 h10 t h22
  have h28 : ¬ p true 0 3 := fun t => c549 h t h13 h24 h22 h19 h10
  exact c1449 h h26 h23 h11 h16 h28 _x29 h25 h27
theorem c16732 (_x5 : ¬ p false 0 5) (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c16729 h t _x18 _x6 _x29 _x17 _x27 _x25 _x1)
  have h1 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h2 : ¬ p false 3 4 := fun t => c16720 h t _x18 _x6 h1 _x29 _x17 _x25 _x1
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : ¬ p false 1 4 := fun t => c16730 h t _x5 h0 h2 _x18 h1 h3 _x17 _x25 _x1
  have h6 : ¬ p false 0 3 := fun t => c16731 h t _x5 _x18 _x6 _x29 _x17 _x27 _x25 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c1020 h _x1 h6 _x5 _x6 h5 t h2 h1)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c1018 h _x1 h6 _x5 _x6 h5 h2 t h1)
  exact c818 h h4 h3 _x18 h0 h7 h8
theorem c16733 (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 3 4 := fun t => c16720 h t _x18 _x6 h1 _x29 _x17 _x25 _x1
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c16729 h t _x18 _x6 _x29 _x17 _x27 _x25 _x1)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c16732 h t _x18 _x6 _x29 _x17 _x27 _x25 _x1)
  have h8 : ¬ p false 0 2 := fun t => c342 h h7 t h6 _x18 h2 h3
  have h9 : ¬ p false 2 4 := fun t => c134 h h7 h4 t h0 h2 _x17
  have h10 : ¬ p false 0 3 := fun t => c368 h h7 t _x18 h6 h0 h3
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c1027 h _x1 h8 h10 _x6 h9 h5 t h1)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c1030 h _x1 h8 h10 _x6 t h9 h5 h1)
  exact c780 h h12 h0 h6 _x18 _x17 h11
theorem c16734 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x21 : p false 5 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x26 : p true 0 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x14 : p false 2 5) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c834 h _x11 _x9 _x16 t _x14 _x21
  have h2 : ¬ p false 2 4 := fun t => c754 h _x11 h0 t _x16 _x17 _x21
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h5 : ¬ p true 4 5 := fun t => c631 h _x26 _x23 h3 _x39 _x41 t
  have h6 : ¬ p true 1 4 := fun t => c167 h _x27 _x22 t h4 h3 _x39
  have h7 : ¬ p true 1 6 := fun t => c187 h _x24 _x22 t _x41 h4 h3
  have h8 : ¬ p true 5 6 := fun t => c673 h _x26 _x24 h3 h4 _x41 t
  have h9 : ¬ p true 3 5 := fun t => c735 h _x27 _x26 t h3 h4 _x41
  have h10 : ¬ p true 2 5 := fun t => c703 h _x26 _x24 _x39 _x41 h4 t
  have h11 : ¬ p true 1 2 := fun t => c149 h _x24 _x22 t h4 _x41 _x39
  exact c1337 h h11 _x29 h6 h7 h10 h9 h5 h8
theorem c16735 (_x33 : p true 2 3) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 5 6 := fun t => c625 h _x26 _x23 _x33 _x37 _x41 t
  have h1 : ¬ p true 1 6 := fun t => c189 h _x23 _x22 t _x41 _x37 _x33
  exact c1337 h _x28 _x29 _x30 h1 _x35 _x38 _x40 h0
theorem c16736 (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 3 := fun t => c128 h h8 t _x17 h7 h0 _x9
  have h11 : ¬ p false 0 2 := fun t => c102 h h8 t h7 _x17 h6 _x9
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1127 h _x1 h11 h10 _x5 _x15 _x18 h4 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c1131 h _x1 h11 h10 _x5 t _x15 _x18 h4)
  have h16 : ¬ p false 3 4 := fun t => c16734 h t h15 h14 h13 h12 _x9 h1 h3 h5 _x29 _x17 _x27 h7 h9
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c153 h h12 h9 t h2 h5 h17
  have h19 : ¬ p true 2 5 := fun t => c689 h h1 h12 h17 h5 h2 t
  have h20 : ¬ p true 1 4 := fun t => c173 h h14 h9 t h17 h3 h2
  have h21 : ¬ p true 4 5 := fun t => c659 h h1 h14 h2 h3 h17 t
  have h22 : ¬ p true 3 5 := fun t => c663 h h1 h14 h2 h5 h17 t
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : ¬ p true 2 3 := fun t => c16735 h t h22 h21 h20 h19 h18 h17 h14 h1 h5 _x29 h9
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h26 : ¬ p false 2 4 := fun t => c790 h h15 h6 h25 t h23 h13
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c13 h h26 t)
  have h28 : ¬ p true 5 6 := fun t => c637 h h1 h14 h27 h17 h3 t
  have h29 : ¬ p true 1 6 := fun t => c181 h h12 h9 t h2 h27 h17
  exact c1337 h h18 _x29 h20 h29 h19 h22 h21 h28
theorem c16737 (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 2 := fun t => c98 h h6 t h5 h4 _x8 _x16
  have h9 : ¬ p false 0 3 := fun t => c16717 h t _x9 _x16 _x6 _x20 _x8 _x17 _x25 _x1
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c1131 h _x1 h8 h9 _x5 t _x15 _x18 _x20)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1127 h _x1 h8 h9 _x5 _x15 _x18 _x20 t)
  have h13 : ¬ p false 2 4 := fun t => c754 h h10 h0 t _x16 _x17 h12
  have h14 : ¬ p true 2 4 := fun t => c169 h h11 h7 h1 t h2 h3
  exact c13 h h13 h14
theorem c16738 (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 3 6 := fun t => c16733 h t _x6 _x29 _x17 _x27 _x25 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p false 1 4 := fun t => c16736 h t _x5 _x15 h2 _x29 _x17 _x27 _x25 _x1
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c16737 h t h10 _x5 _x15 h2 _x6 h4 h5 _x17 _x25 _x1
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c173 h t h8 h11 h13 h3 h1
  have h15 : ¬ p true 5 6 := fun t => c517 h h9 h8 h11 h13 h3 t
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 4 5 := fun t => c72 h h7 h16 h0 h5 _x17 t
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1018 h _x1 t _x5 _x6 h10 h12 h18 h4)
  have h21 : ¬ p true 1 6 := fun t => c539 h h9 h8 t h3 h13 h19
  have h22 : ¬ p false 1 6 := fun t => c336 h h20 h16 h6 h17 t h5
  exact c11 h h22 h21
theorem c16739 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 3 5 := fun t => c645 h _x24 _x23 _x34 _x41 _x42 t
  have h1 : ¬ p true 0 5 := fun t => c685 h t _x24 _x37 _x34 _x36 _x42
  have h2 : ¬ p true 4 5 := fun t => c669 h _x24 _x23 _x36 _x42 t _x37
  have h3 : ¬ p true 2 5 := fun t => c683 h _x27 _x24 _x37 _x34 t _x42
  exact c1341 h _x28 _x29 _x30 _x32 h1 h3 h0 h2
theorem c16740 (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c733 h _x27 _x26 t _x34 _x37 _x39
  have h1 : ¬ p true 3 5 := fun t => c737 h _x27 _x26 t _x37 _x34 _x36
  have h2 : ¬ p true 4 5 := fun t => c699 h _x26 _x24 _x39 _x36 _x34 t
  exact c1337 h _x28 _x29 _x30 _x32 h0 h1 h2 _x42
theorem c16741 (_x40 : p true 4 5) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c687 h _x27 _x24 _x37 _x40 t _x36
  have h1 : ¬ p true 3 5 := fun t => c665 h _x24 _x23 _x36 _x41 _x40 t
  exact c1340 h _x28 _x29 _x30 _x32 _x26 h0 h1 _x42
theorem c16742 (_x9 : p false 1 4) (_x5 : p false 0 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t h1 h0 _x14
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t h0 h1 _x17
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 1 2 := fun t => c147 h _x27 _x22 t h5 h3 _x39
  have h7 : ¬ p false 0 3 := fun t => c128 h _x4 t _x17 _x14 h0 _x9
  have h8 : ¬ p false 0 2 := fun t => c102 h _x4 t _x14 _x17 h1 _x9
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : ¬ p true 1 6 := fun t => c16248 h h9 _x5 _x41 h5 t _x10 _x36 _x4 _x22
  have h12 : ¬ p true 1 4 := fun t => c169 h h9 _x22 t h5 _x36 _x39
  have h13 : ¬ p true 5 6 := fun t => c16739 h t h12 h11 h10 h9 h6 h5 h3 _x36 _x41 _x29 _x27
  have h14 : ¬ p true 0 5 := fun t => c16740 h t h13 h12 h11 h9 h6 h5 h3 _x36 _x39 _x29 _x27
  have h15 : ¬ p true 4 5 := fun t => c16741 h t h14 h13 h12 h11 h10 h9 h6 h3 _x36 _x41 _x29 _x27
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c1338 h h6 _x29 h12 h11 h14 t h15 h13)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c1339 h h6 _x29 h12 h11 h14 t h15 h13)
  exact c691 h _x27 h9 h16 h17 h5 _x41
theorem c16743 (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 6 := fun t => c16733 h t _x6 _x29 _x17 _x27 _x25 _x1
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c16738 h t _x15 _x6 _x29 _x17 _x27 _x25 _x1)
  have h12 : ¬ p false 3 4 := fun t => c138 h h11 h8 t h5 h0 h7
  have h13 : ¬ p false 2 4 := fun t => c134 h h11 h8 t h0 h5 _x17
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : ¬ p false 1 4 := fun t => c16742 h t h11 h10 h2 h4 _x29 _x17 _x27 h6 h7 h8 h9
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c173 h t h9 h17 h14 h2 h10
  have h19 : ¬ p true 2 3 := fun t => c171 h _x27 h9 h17 h14 t h10
  have h20 : ¬ p true 0 3 := fun t => c169 h t h9 h17 h15 h10 h2
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h24 : ¬ p false 4 5 := fun t => c72 h h8 h21 h0 h5 _x17 t
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c2022 h h1 h12 h24 h16 t h13 _x6 h5 h23 h11 h0)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c1813 h h16 h13 h12 h24 _x6 _x15 h1 t)
  exact c324 h h11 h21 h22 h5 h25 h26
theorem c16744 (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c786 h _x9 h0 _x15 t _x17 _x16
  have h2 : ¬ p false 1 6 := fun t => c838 h t _x9 _x16 _x17 _x14 _x15
  exact c1128 h _x1 _x2 _x3 _x5 h2 _x18 _x20 h1
theorem c16745 (_x13 : p false 2 4) (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h3 : ¬ p false 3 6 := fun t => c16733 h t _x6 _x29 _x17 _x27 _x25 _x1
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c16743 h t _x6 _x29 _x17 _x27 _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 0 3 := fun t => c128 h h5 t _x17 h1 h0 _x9
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 0 2 := fun t => c102 h h5 t h1 _x17 h7 _x9
  have h9 : ¬ p false 3 4 := fun t => c16744 h t h8 h6 _x9 _x5 h4 h3 h2 _x17 h1 _x1
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h16 : ¬ p true 1 5 := fun t => c16591 h _x17 _x29 t _x25 _x1
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h19 : ¬ p true 2 5 := fun t => c16471 h _x13 h6 h9 _x17 h10 h2 _x27 h17 h7 h4 t h5 _x1
  have h20 : ¬ p false 5 6 := fun t => c816 h _x9 h7 _x17 t h4 _x13
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c1128 h _x1 h8 h6 _x5 t h3 h2 h20)
  have h23 : ¬ p true 2 3 := fun t => c625 h h13 h11 t h10 h15 h21
  have h24 : ¬ p true 1 4 := fun t => c517 h h13 h18 t h10 h14 h21
  have h25 : ¬ p true 2 4 := fun t => c637 h h13 h11 t h10 h14 h21
  have h26 : ¬ p false 4 5 := fun t => c814 h h22 h7 _x17 t _x13 h4
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c19 h h26 t)
  have h28 : ¬ p true 2 6 := fun t => c14520 h h27 h19 h14 h21 h13 h16 t _x27 h12 h24 h10 _x29
  have h29 : ¬ p true 1 6 := fun t => c539 h h13 h18 t h14 h10 h27
  exact c1187 h _x29 h24 h16 h29 h23 h25 h19 h28
theorem c16746 (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c16743 h t _x6 _x29 _x17 _x27 _x25 _x1)
  have h3 : ¬ p false 3 6 := fun t => c16733 h t _x6 _x29 _x17 _x27 _x25 _x1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 0 3 := fun t => c128 h h9 t _x17 h8 h0 _x9
  have h12 : ¬ p false 0 2 := fun t => c102 h h9 t h8 _x17 h7 _x9
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p false 3 4 := fun t => c16744 h t h12 h11 _x9 _x5 h2 h3 h5 _x17 h8 _x1
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p false 2 4 := fun t => c16745 h t _x9 _x5 _x6 _x29 _x17 _x27 _x25 _x1
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c1022 h _x1 h12 _x5 _x6 h17 h15 t h5)
  have h20 : ¬ p true 1 2 := fun t => c147 h _x27 h10 t h18 h16 h4
  have h21 : ¬ p true 5 6 := fun t => c637 h h1 h14 h18 h16 h4 t
  have h22 : ¬ p true 2 5 := fun t => c703 h h1 h13 h4 h6 h18 t
  have h23 : ¬ p true 3 5 := fun t => c643 h h1 h14 h18 h6 h4 t
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h25 : ¬ p false 2 3 := fun t => c800 h _x9 h7 t h2 h24 h19
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h27 : ¬ p true 1 4 := fun t => c167 h _x27 h10 t h18 h26 h4
  have h28 : ¬ p true 4 5 := fun t => c631 h h1 h14 h26 h4 h6 t
  exact c16735 h h26 h23 h28 h27 h22 h20 h16 h14 h1 h6 _x29 h10
theorem c16747 (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x39 : p true 3 6) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 2 4 := fun t => c126 h h4 _x3 _x17 h3 h0 t
  have h7 : ¬ p false 3 4 := fun t => c16717 h _x3 _x9 t _x6 _x20 _x8 _x17 _x25 _x1
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c1025 h _x1 t _x5 _x6 _x9 h6 h7 _x20)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h10 : ¬ p false 5 6 := fun t => c344 h _x3 h8 _x15 t h3 _x8
  have h11 : ¬ p true 5 6 := fun t => c517 h h2 h5 h1 h9 _x39 t
  exact c21 h h10 h11
theorem c16748 (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 2 := fun t => c98 h h2 t h1 h0 _x8 _x16
  have h4 : ¬ p false 4 5 := fun t => c16582 h _x16 h3 t _x20 _x18 _x15 _x8 _x25 _x1
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c1024 h _x1 h3 _x5 _x6 _x9 t h4 _x20)
  have h6 : ¬ p false 5 6 := fun t => c804 h h0 _x8 _x16 h5 _x15 t
  exact c16454 h h5 h6 _x17 _x18 _x16 _x20 h0 _x8 _x15 h2 _x1
theorem c16749 (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c16743 h t _x6 _x29 _x17 _x27 _x25 _x1)
  have h2 : ¬ p false 3 6 := fun t => c16733 h t _x6 _x29 _x17 _x27 _x25 _x1
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c16591 h _x17 _x29 t _x25 _x1
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : ¬ p false 1 4 := fun t => c16746 h t _x5 _x6 _x29 _x17 _x27 _x25 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c523 h h10 h9 h12 h5 h3 t
  have h14 : ¬ p false 0 3 := fun t => c16747 h t h11 _x5 h1 h3 _x6 h4 h7 _x17 _x25 _x1
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c16748 h t h11 _x5 h1 h2 _x6 h4 h7 _x17 _x25 _x1
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c1020 h _x1 h14 _x5 _x6 h11 t h16 h4)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c1018 h _x1 h14 _x5 _x6 h11 h16 t h4)
  have h20 : ¬ p true 5 6 := fun t => c517 h h10 h9 h12 h17 h3 t
  have h21 : ¬ p false 0 2 := fun t => c72 h h8 t h0 h7 _x17 h19
  have h22 : ¬ p false 1 6 := fun t => c814 h t h7 _x17 h19 h18 h1
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h25 : ¬ p true 2 3 := fun t => c177 h h23 h9 h12 h5 h3 t
  have h26 : ¬ p true 1 2 := fun t => c197 h h15 h23 t h12 h5 h3
  have h27 : ¬ p true 2 6 := fun t => c173 h h23 h9 h12 h17 h3 t
  have h28 : ¬ p true 4 5 := fun t => c579 h h10 h15 h3 h24 h12 t
  have h29 : ¬ p true 2 4 := fun t => c185 h h23 h9 h24 h3 h17 t
  exact c1537 h h26 h25 h29 h27 h6 h13 h28 h20
theorem c16750 (_x9 : p false 1 4) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t _x8 h0 _x14
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 2 3 := fun t => c130 h _x5 _x4 _x9 h0 t _x17
  have h4 : ¬ p false 0 2 := fun t => c102 h _x4 t _x14 _x17 _x8 _x9
  have h5 : ¬ p false 1 6 := fun t => c472 h _x5 _x4 _x9 t _x15 _x14
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  exact c189 h h7 _x22 h8 _x41 h2 h6
theorem c16751 (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x31 : ¬ p true 1 5) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t h0 _x8 _x17
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : ¬ p true 2 3 := fun t => c167 h _x27 _x22 h4 h2 t h3
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : ¬ p true 1 2 := fun t => c147 h _x27 _x22 t h2 h6 h3
  have h8 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 _x8 _x17 t
  have h9 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 _x15 t _x8 _x17
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p false 0 3 := fun t => c2022 h _x18 _x16 h8 _x9 h9 h1 _x6 _x8 t _x5 h0
  have h13 : ¬ p true 3 5 := fun t => c519 h _x27 _x22 h4 h10 t h3
  have h14 : ¬ p true 0 5 := fun t => c539 h t _x22 h11 h3 h6 h10
  have h15 : ¬ p true 0 2 := fun t => c185 h t _x22 h11 h3 h6 h2
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h17 : ¬ p true 2 6 := fun t => c16248 h h16 _x5 _x41 h2 h11 _x10 t _x4 _x22
  have h18 : ¬ p true 5 6 := fun t => c521 h h16 _x22 h4 h10 t h3
  exact c1555 h h15 h7 h5 h17 h14 _x31 h13 h18
theorem c16752 (_x6 : ¬ p false 0 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p true 1 5 := fun t => c16591 h _x17 _x29 t _x25 _x1
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 3 6 := fun t => c16733 h t _x6 _x29 _x17 _x27 _x25 _x1
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c16743 h t _x6 _x29 _x17 _x27 _x25 _x1)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c16749 h t _x6 _x29 _x17 _x27 _x25 _x1)
  have h12 : ¬ p false 3 4 := fun t => c138 h h11 h7 t h4 h0 h6
  have h13 : ¬ p false 2 4 := fun t => c134 h h11 h7 t h0 h4 _x17
  have h14 : ¬ p false 1 4 := fun t => c16750 h t h11 h10 h2 h4 _x17 h6 h7 h8
  have h15 : ¬ p false 0 2 := fun t => c16751 h t h14 h12 h11 h10 h9 _x6 h2 h3 h4 _x17 _x27 h5 h7 h8
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c1030 h _x1 h15 t _x6 h14 h13 h12 h1)
  have h17 : ¬ p false 4 5 := fun t => c108 h h7 h16 h4 h0 h6 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c2022 h h9 h12 h17 h14 t h13 _x6 h4 h16 h11 h0)
  exact c352 h h11 h16 h4 h18 h10 h6
theorem c16753 (_x9 : p false 1 4) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c16752 h t _x29 _x17 _x27 _x25 _x1)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 3 6 := fun t => c590 h h0 h2 _x9 h1 _x17 t
  exact c16736 h _x9 _x5 _x15 h3 _x29 _x17 _x27 _x25 _x1
theorem c16754 (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x5 : ¬ p false 0 5) (_x36 : p true 2 6) (_x6 : p false 0 6) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 0 2 := fun t => c314 h _x6 t h0 h3 _x17 _x18
  have h7 : ¬ p false 4 5 := fun t => c602 h _x6 h5 t h3 _x8 _x18
  have h8 : ¬ p false 2 4 := fun t => c710 h _x6 h5 t h4 _x17 _x18
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c1034 h _x1 h6 t _x5 _x9 h8 h7 _x20)
  have h12 : ¬ p true 1 6 := fun t => c459 h h2 h9 _x36 t h1 h10
  have h13 : ¬ p false 1 6 := fun t => c364 h _x6 h11 _x17 h4 h0 t
  exact c11 h h13 h12
theorem c16755 (_x2 : p false 0 2) (_x39 : p true 3 6) (_x26 : p true 0 5) (_x6 : p false 0 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c78 h _x4 _x2 h0 _x10 _x17 t
  have h2 : ¬ p true 3 4 := fun t => c16589 h _x2 _x39 _x26 t _x6 _x17 _x8 _x14 _x4 _x22
  exact c16 h h1 h2
theorem c16756 (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c16752 h t _x29 _x17 _x27 _x25 _x1)
  have h3 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h11 : ¬ p false 1 4 := fun t => c16753 h t _x5 _x15 _x29 _x17 _x27 _x25 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c16754 h t h11 _x5 h1 h2 h3 h5 _x17 _x25 _x1
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p false 0 2 := fun t => c16755 h t h14 h10 h2 h5 _x17 h6 h7 h8 h9
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c177 h h16 h9 h12 h4 h14 t
  have h18 : ¬ p true 3 4 := fun t => c173 h h16 h9 h12 t h14 h1
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h21 : ¬ p false 1 6 := fun t => c260 h h2 h8 h20 h19 h0 t
  have h22 : ¬ p false 5 6 := fun t => c714 h h2 h8 h20 h19 h7 t
  have h23 : ¬ p false 2 4 := fun t => c14340 h h8 h13 h21 h7 h3 _x1 t _x5 h6 _x15 h20 h5
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  exact c397 h h10 h9 h12 h25 h1 h24
theorem c16757 (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c16752 h t _x29 _x17 _x27 _x25 _x1)
  have h2 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c16756 h t _x15 _x29 _x17 _x27 _x25 _x1)
  have h11 : ¬ p false 3 4 := fun t => c138 h h10 h7 t h4 h0 h6
  have h12 : ¬ p false 2 4 := fun t => c134 h h10 h7 t h0 h4 _x17
  have h13 : ¬ p false 3 6 := fun t => c374 h h1 h10 h6 h0 h4 t
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : ¬ p false 1 4 := fun t => c16742 h t h10 h9 h15 h3 _x29 _x17 _x27 h5 h6 h7 h8
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c173 h t h8 h17 h14 h15 h9
  have h19 : ¬ p true 2 3 := fun t => c171 h _x27 h8 h17 h14 t h9
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : ¬ p false 1 6 := fun t => c334 h h1 h20 h6 _x17 h4 t
  exact c2077 h h20 _x15 h22 h16 h12 h21 h13 h1 h5 h11 h4 h7
theorem c16758 (_x29 : ¬ p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 4 6 := fun t => c16715 h t _x29 _x17 _x27 _x25 _x1
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c16752 h t _x29 _x17 _x27 _x25 _x1)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c16757 h t _x29 _x17 _x27 _x25 _x1)
  have h9 : ¬ p false 3 4 := fun t => c718 h h7 h3 t _x17 h2 h8
  have h10 : ¬ p false 0 5 := fun t => c378 h h7 t _x17 h5 h0 h8
  have h11 : ¬ p false 1 4 := fun t => c470 h h7 h3 t h1 h2 h8
  have h12 : ¬ p false 4 5 := fun t => c482 h h7 h3 t h1 h0 h8
  have h13 : ¬ p false 0 3 := fun t => c362 h h7 t _x17 h1 h0 h8
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h16 : ¬ p false 3 6 := fun t => c16483 h t h10 h13 _x17 h6 h12 h9 h7 h1 h5 h3 _x1
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c1033 h _x1 t h13 h10 h11 h9 h12 h6)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  exact c16589 h h17 h18 h15 h14 h7 _x17 h5 h2 h3 h4
theorem c16759 (_x18 : p false 3 6) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16758 h t _x17 _x27 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 2 3 := fun t => c130 h h3 h4 _x9 h0 t _x17
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : ¬ p false 0 3 := fun t => c128 h h4 t _x17 h7 h0 _x9
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 4 6 := fun t => c768 h _x9 h0 h7 _x17 _x18 t
  have h13 : ¬ p false 1 6 := fun t => c592 h h3 h4 _x9 t _x18 _x17
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p true 2 4 := fun t => c155 h _x27 h11 h1 h6 t h14
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : ¬ p false 1 3 := fun t => c134 h h3 h4 h16 h0 t _x17
  have h18 : ¬ p false 2 6 := fun t => c832 h h10 _x9 h16 t _x18 _x17
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c1736 h h8 h17 h5 t _x6 h13 h18 h12)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : ¬ p true 2 5 := fun t => c16367 h h13 h12 _x27 h10 h1 h18 t _x25 _x1
  have h22 : ¬ p false 0 2 := fun t => c78 h h4 t h0 h10 _x17 h19
  have h23 : ¬ p false 5 6 := fun t => c774 h _x9 h0 h7 t _x18 h19
  have h24 : ¬ p true 1 5 := fun t => c16669 h _x9 h20 h19 _x17 h9 _x18 h1 t h7
  have h25 : ¬ p true 1 4 := fun t => c175 h h9 h11 t h14 h20 h6
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h28 : ¬ p true 3 5 := fun t => c281 h h26 h11 h1 t h27 h20
  have h29 : ¬ p true 3 4 := fun t => c161 h h26 h11 h1 t h14 h20
  exact c1811 h _x25 h25 h15 h29 h2 h24 h21 h28
theorem c16760 (_x8 : p false 1 3) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c138 h h2 _x4 t _x8 h0 _x14
  have h4 : ¬ p false 2 4 := fun t => c134 h h2 _x4 t h0 _x8 _x17
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  exact c159 h _x27 _x22 _x29 h5 h6 _x36
theorem c16761 (_x20 : p false 4 6) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x5 : p false 0 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 6 := fun t => c486 h _x5 _x4 _x20 t h0 _x14
  have h2 : ¬ p false 5 6 := fun t => c436 h _x4 _x2 h0 _x10 t _x20
  exact c1735 h _x3 _x8 _x12 _x16 _x6 h1 _x15 h2
theorem c16762 (_x2 : p false 0 2) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 1 3 := fun t => c16760 h t h1 _x29 _x17 _x27 _x14 _x4 _x22
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c130 h h4 _x4 _x9 h0 t _x17
  have h6 : ¬ p false 0 3 := fun t => c128 h _x4 t _x17 _x14 h0 _x9
  have h7 : ¬ p false 3 4 := fun t => c78 h _x4 _x2 h0 _x10 _x17 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 h8 t h1
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c16761 h t h7 _x2 h2 _x15 _x6 h5 h6 h4 _x10 _x14 _x4
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c1736 h h6 h2 h5 h7 _x6 t _x15 h11)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c1733 h h6 h2 h5 h7 _x6 _x15 h11 t)
  exact c476 h h4 _x4 h10 h0 h12 h13
theorem c16763 (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x35 : ¬ p true 2 5) (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c1811 h _x25 _x30 _x34 _x37 _x26 _x31 _x35 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1810 h _x25 _x30 _x34 _x37 _x26 _x31 _x35 t)
  exact c309 h _x23 _x22 _x32 h1 h0 _x33
theorem c16764 (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 5 := fun t => c16361 h _x24 _x23 _x33 _x39 _x32 _x27 _x29 _x36 t _x25 _x22
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c16763 h t _x34 _x37 h0 _x31 _x32 _x23 _x33 h1 _x25 _x22)
  have h3 : ¬ p true 4 6 := fun t => c225 h _x24 _x23 _x36 t h2 _x29
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c14384 h _x34 h2 _x36 _x39 h1 _x23 _x25 h3 _x22 t h0)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c15763 h _x25 _x36 h3 _x31 t _x37 _x39 h0 _x23 _x22 _x27 _x29)
  exact c309 h _x23 _x22 _x32 h4 h5 _x33
theorem c16765 (_x37 : ¬ p true 3 4) (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x29 : p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 5 := fun t => c16361 h _x24 _x23 _x33 _x39 _x32 _x27 _x29 _x36 t _x25 _x22
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c16764 h t _x37 _x31 _x32 _x23 _x36 _x39 _x33 _x24 _x29 _x27 _x25 _x22)
  have h3 : ¬ p true 4 6 := fun t => c165 h _x23 _x22 _x29 _x39 t h2
  have h4 : ¬ p true 1 4 := fun t => c231 h _x27 _x24 _x29 t h2 _x36
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c1801 h _x25 h4 _x37 h3 h1 _x31 h0 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c1800 h _x25 h4 _x37 h3 h1 _x31 h0 t)
  exact c309 h _x23 _x22 _x32 h6 h5 _x33
theorem c16766 (_x32 : p true 1 6) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 2 3 := fun t => c130 h h2 h3 _x9 h0 t _x17
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 1 5 := fun t => c16686 h _x9 _x36 _x16 _x32 _x24 _x17 _x27 _x39 _x29 t _x25 _x22
  have h7 : ¬ p true 2 5 := fun t => c16361 h _x24 _x23 h5 _x39 _x32 _x27 _x29 _x36 t _x25 _x22
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16765 h t h6 _x32 _x23 _x36 _x39 h5 _x24 _x29 _x27 _x25 _x22)
  have h9 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 h8 t _x36
  have h10 : ¬ p true 1 4 := fun t => c171 h _x27 _x22 t h8 h5 _x36
  have h11 : ¬ p true 4 6 := fun t => c161 h _x23 _x22 _x29 h8 t _x36
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c1806 h _x25 h10 h9 h11 h1 h6 h7 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c1805 h _x25 h10 h9 h11 h1 h6 h7 t)
  exact c309 h _x23 _x22 _x32 h13 h12 h5
theorem c16767 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x34 : ¬ p true 2 4) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c10708 h _x23 _x42 t _x36 _x25 _x39 _x41 _x22 _x33 _x34 _x29)
  exact c281 h _x23 _x22 _x29 h0 _x42 _x36
theorem c16768 (_x16 : p false 3 4) (_x23 : p true 0 2) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 2 3 := fun t => c130 h h2 h3 _x9 h0 t _x17
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c128 h h3 t _x17 _x14 h0 _x9
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c16766 h t _x16 _x23 _x36 _x39 h7 _x9 _x29 _x17 _x27 _x25 _x22
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c766 h h9 h0 _x14 _x17 _x16 t
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 _x29 h5 t h11
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c754 h h9 h0 h13 _x16 _x17 t
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  exact c16767 h h15 h11 h5 _x29 _x25 _x22 _x36 _x39 _x23 h12
theorem c16769 (_x15 : ¬ p false 2 6) (_x39 : p true 3 6) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 2 3 := fun t => c130 h h2 h3 _x9 h0 t _x17
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c128 h h3 t _x17 _x14 h0 _x9
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : ¬ p false 0 2 := fun t => c16762 h t _x15 _x6 _x9 _x29 _x17 _x27 _x10 _x14 h3 _x22
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c16768 h t h10 h8 _x39 _x9 _x29 _x17 _x27 _x14 _x25 _x22
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 h12 t h8
  have h14 : ¬ p true 1 4 := fun t => c171 h _x27 _x22 t h12 h5 h8
  have h15 : ¬ p true 4 6 := fun t => c161 h h10 _x22 _x29 h12 t h8
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c486 h h2 h3 h16 t h0 _x14
  have h18 : ¬ p true 1 5 := fun t => c16692 h _x9 _x15 h11 h12 h17 h16 _x6 h6 _x17 _x27 _x29 t _x25 _x22
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p true 2 5 := fun t => c16361 h h7 h10 h5 _x39 h19 _x27 _x29 h8 t _x25 _x22
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c10698 h _x25 h10 h20 h18 t h8 _x39 h15 _x22 h13 h1)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c1805 h _x25 h14 h13 h15 h1 h18 h20 t)
  exact c309 h h10 _x22 h19 h22 h21 h5
theorem c16770 (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16758 h t _x17 _x27 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 2 3 := fun t => c130 h h3 h4 _x9 h0 t _x17
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : ¬ p false 0 3 := fun t => c128 h h4 t _x17 h7 h0 _x9
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 3 6 := fun t => c16759 h t _x6 _x9 _x17 _x27 _x25 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c16769 h t h12 _x6 _x9 h1 _x17 _x27 h9 h7 _x25 h10)
  have h14 : ¬ p true 2 5 := fun t => c16520 h _x17 h9 _x1 h1 h13 t h4
  have h15 : ¬ p false 4 6 := fun t => c488 h h3 h4 t h13 h0 h9
  have h16 : ¬ p false 5 6 := fun t => c468 h h3 h4 _x9 h0 h13 t
  have h17 : ¬ p false 1 6 := fun t => c472 h h3 h4 _x9 t h13 h7
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p true 2 4 := fun t => c155 h _x27 h10 h1 h6 t h18
  have h21 : ¬ p false 1 3 := fun t => c16750 h _x9 h3 h13 h18 t _x17 h7 h4 h10
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c1734 h h8 h21 h5 t _x6 h17 h15 h16)
  have h23 : ¬ p false 0 2 := fun t => c78 h h4 t h0 h9 _x17 h22
  have h24 : ¬ p true 1 5 := fun t => c16696 h _x9 h13 h22 _x17 _x27 h1 t h4
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h26 : ¬ p true 1 4 := fun t => c203 h _x27 h25 h6 h1 t h18
  have h27 : ¬ p true 3 4 := fun t => c189 h h25 h10 h19 h18 t h6
  exact c16763 h h26 h20 h27 h14 h24 h19 h25 h6 h2 _x25 h10
theorem c16771 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c16758 h t _x17 _x27 _x25 _x1)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 3 := fun t => c128 h h6 t _x17 h5 h0 _x9
  have h9 : ¬ p false 2 3 := fun t => c130 h h3 h6 _x9 h0 t _x17
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c16770 h t _x9 _x17 _x27 _x25 _x1)
  have h12 : ¬ p false 2 6 := fun t => c470 h h11 h6 _x9 h4 h5 t
  have h13 : ¬ p false 3 6 := fun t => c590 h h11 h6 _x9 h4 _x17 t
  have h14 : ¬ p false 4 6 := fun t => c494 h h11 h3 h5 h0 _x9 t
  have h15 : ¬ p false 5 6 := fun t => c466 h h11 h6 _x9 h0 h5 t
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h20 : ¬ p false 1 3 := fun t => c16760 h t h16 h1 _x17 _x27 h5 h6 h7
  have h21 : ¬ p true 2 4 := fun t => c155 h _x27 h7 h1 h10 t h18
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h23 : ¬ p true 0 2 := fun t => c16767 h h19 h18 h10 h1 _x25 h7 h16 h17 t h21
  have h24 : ¬ p false 1 6 := fun t => c478 h h11 h6 h22 h5 h4 t
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h23)
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c1732 h h8 h20 h9 t h24 h12 h14 h15)
  exact c78 h h6 h25 h0 h4 _x17 h26
theorem c16772 (_x18 : p false 3 6) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c648 h _x4 _x2 _x14 _x17 _x18 t
  have h4 : ¬ p false 5 6 := fun t => c708 h h2 _x4 _x13 _x12 _x18 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : ¬ p true 0 2 := fun t => c225 h _x24 t _x36 h5 _x30 _x29
  have h8 : ¬ p true 1 5 := fun t => c563 h _x27 _x24 h0 _x30 t h6
  have h9 : ¬ p true 4 5 := fun t => c551 h _x27 _x24 _x29 _x30 t h6
  exact c13066 h _x6 _x29 h7 _x30 _x16 h8 h9
theorem c16773 (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x27 : p true 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 1 5 := fun t => c563 h _x27 _x24 h0 _x30 t _x42
  have h2 : ¬ p true 4 5 := fun t => c551 h _x27 _x24 _x29 _x30 t _x42
  exact c13066 h _x6 _x29 _x23 _x30 _x16 h1 h2
theorem c16774 (_x31 : p true 1 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c567 h _x27 _x24 _x37 t _x31 _x32
  have h1 : ¬ p true 3 5 := fun t => c571 h _x27 _x24 t _x31 _x30 _x41
  exact c16700 h _x33 _x23 _x42 h1 _x37 h0 _x41 _x24 _x27 _x39 _x29 _x22
theorem c16775 (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c78 h _x4 _x2 h0 _x10 _x17 t
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 _x29 h4 t _x36
  have h6 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 h4 t _x36
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h9 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 h0 h7
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c243 h _x27 h10 h4 _x30 t _x36
  have h12 : ¬ p false 3 6 := fun t => c16772 h t h10 h8 h7 h3 _x2 _x6 _x36 _x30 _x29 _x17 _x27 _x14 _x4
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c173 h t _x22 _x30 h4 h13 _x36
  have h15 : ¬ p true 5 6 := fun t => c16773 h t h14 h10 h3 _x6 _x30 _x29 _x27
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c436 h _x4 _x2 h0 _x10 h16 t
  have h18 : ¬ p false 1 6 := fun t => c476 h h2 _x4 h7 h0 t h16
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p true 1 5 := fun t => c16774 h t h20 h19 h15 h14 h13 h10 h6 h4 _x30 _x29 _x27 _x22
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c13066 h _x6 _x29 h14 _x30 h3 h21 t)
  have h23 : p true 3 5 := Classical.byContradiction (fun t => c1560 h h14 h11 h6 h5 h1 h21 t h15)
  exact c507 h _x27 _x22 _x29 h23 h22 h19
theorem c16776 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c16758 h t _x17 _x27 _x25 _x1)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 1 3 := fun t => c16760 h t h6 h5 _x17 _x27 h4 h3 h2
  have h8 : ¬ p false 1 4 := fun t => c16771 h t _x17 _x27 _x25 _x1
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h13 : ¬ p false 2 3 := fun t => c140 h h11 h3 _x16 t h0 h12
  have h14 : ¬ p false 1 6 := fun t => c600 h h11 h3 _x16 _x18 t h12
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c1180 h _x1 h7 h8 h14 _x2 h13 t _x15)
  have h17 : ¬ p true 4 6 := fun t => c203 h _x27 h1 h15 h5 h9 t
  have h18 : ¬ p false 4 6 := fun t => c762 h h12 h0 h16 t _x18 _x17
  exact c20 h h18 h17
theorem c16777 (_x18 : p false 3 6) (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c16758 h t _x17 _x27 _x25 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 3 4 := fun t => c16776 h t _x18 _x2 _x15 _x17 _x27 _x25 _x1
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 2 4 := fun t => c159 h _x27 h5 h3 h7 t h2
  have h9 : ¬ p true 4 6 := fun t => c161 h h1 h5 h3 h7 t h2
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  exact c762 h h4 h0 h10 h11 _x18 _x17
theorem c16778 (_x2 : ¬ p false 0 2) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 1 4 := fun t => c16771 h t _x17 _x27 _x25 _x1
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c16758 h t _x17 _x27 _x25 _x1)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : ¬ p false 3 6 := fun t => c16777 h t _x2 _x15 _x17 _x27 _x25 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c173 h h11 h10 h3 t h13 h1
  have h15 : ¬ p true 2 4 := fun t => c211 h _x27 h11 t h3 h4 h13
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : ¬ p false 2 3 := fun t => c140 h h6 h9 h16 t h0 h7
  have h19 : ¬ p false 0 3 := fun t => c126 h h9 t _x17 h7 h0 h17
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : ¬ p true 4 6 := fun t => c203 h _x27 h11 h20 h4 h3 t
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h22)
  have h24 : ¬ p false 1 6 := fun t => c486 h h6 h9 h23 t h0 h8
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h26 : ¬ p true 2 5 := fun t => c16361 h h21 h11 h20 h13 h25 _x27 h4 h1 t _x25 h10
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c16765 h h14 t h25 h11 h1 h13 h20 h21 h4 _x27 _x25 h10)
  exact c16687 h h11 h15 h3 h26 h1 h21 h13 h4 h27 _x25 h10
theorem c16779 (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c16771 h t _x17 _x27 _x25 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c16758 h t _x17 _x27 _x25 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c16778 h t _x15 _x17 _x27 _x25 _x1)
  have h10 : ¬ p false 3 4 := fun t => c78 h h6 h9 h0 h4 _x17 t
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c16775 h h9 t h8 h2 h3 _x17 _x27 h4 h5 h6 h7)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h13 : ¬ p true 2 4 := fun t => c159 h _x27 h7 h3 h12 t h8
  have h14 : ¬ p true 2 3 := fun t => c171 h _x27 h7 h2 h12 t h8
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : ¬ p true 1 2 := fun t => c11074 h h5 h6 h8 t h3 _x1 h16 _x17 h1 h15 h11
  exact c10862 h h6 h8 h17 h1 _x1 h16 _x17 h5 h13 h11 h3
theorem c16780 (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c78 h _x4 _x2 h0 _x10 _x17 t
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c488 h h4 _x4 t _x15 h0 _x10
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c368 h h4 t _x18 _x15 h0 _x10
  have h8 : ¬ p false 1 6 := fun t => c318 h h4 _x2 h0 t _x18 _x17
  have h9 : ¬ p false 2 4 := fun t => c712 h h4 _x4 t _x15 _x18 _x17
  have h10 : ¬ p false 4 5 := fun t => c660 h _x4 _x2 _x15 _x18 _x17 t
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h15 : ¬ p true 0 2 := fun t => c215 h _x27 t h13 h2 _x29 h12
  have h16 : ¬ p true 1 2 := fun t => c227 h _x27 h11 _x29 t h13 h6
  have h17 : ¬ p true 2 3 := fun t => c155 h _x27 _x22 _x29 t h13 h6
  have h18 : ¬ p true 1 5 := fun t => c567 h _x27 h11 h2 h14 t h12
  have h19 : ¬ p true 5 6 := fun t => c503 h _x27 _x22 _x29 h2 h14 t
  have h20 : ¬ p true 3 5 := fun t => c507 h _x27 _x22 _x29 t h14 h6
  exact c1555 h h15 h16 h17 _x36 h3 h18 h20 h19
theorem c16781 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 5 6 := fun t => c16773 h t _x23 _x24 _x16 _x6 _x30 _x29 _x27
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 1 5 := fun t => c16774 h t _x32 _x41 h0 _x23 _x39 _x24 _x33 h1 _x30 _x29 _x27 _x22
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c13066 h _x6 _x29 _x23 _x30 _x16 h3 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c1545 h _x23 _x33 _x34 _x36 h2 h3 t h0)
  exact c507 h _x27 _x22 _x29 h5 h4 _x41
theorem c16782 (_x31 : p true 1 5) (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c567 h _x27 _x24 _x37 t _x31 _x32
  have h1 : ¬ p true 3 5 := fun t => c571 h _x27 _x24 t _x31 _x30 _x41
  exact c16701 h _x23 _x30 _x42 h1 _x37 h0 _x41 _x24 _x27 _x39 _x29 _x22
theorem c16783 (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 5 6 := fun t => c16773 h t _x23 _x24 _x16 _x6 _x30 _x29 _x27
  have h2 : ¬ p true 1 5 := fun t => c16782 h t h1 _x24 _x32 _x23 _x39 h0 _x41 _x30 _x29 _x27 _x22
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c13066 h _x6 _x29 _x23 _x30 _x16 h2 t)
  have h4 : ¬ p true 3 5 := fun t => c507 h _x27 _x22 _x29 t h3 _x41
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c16781 h t _x34 _x24 _x32 _x23 _x39 _x36 _x16 _x6 _x41 _x30 _x29 _x27 _x22)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c1550 h _x23 t _x34 _x36 h5 h2 h4 h1)
  exact c235 h _x27 _x24 h6 h7 _x30 _x41
theorem c16784 (_x13 : p false 2 4) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c488 h h3 _x4 t _x15 h0 _x10
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p false 1 6 := fun t => c480 h h3 _x4 _x13 _x15 t _x10
  have h7 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 h0 _x13
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h10 : ¬ p true 5 6 := fun t => c16773 h t _x23 h9 _x16 _x6 _x30 _x29 _x27
  have h11 : ¬ p true 1 5 := fun t => c16782 h t h10 h9 h8 _x23 _x39 h1 h5 _x30 _x29 _x27 _x22
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c13066 h _x6 _x29 _x23 _x30 _x16 h11 t)
  have h13 : ¬ p true 3 5 := fun t => c507 h _x27 _x22 _x29 t h12 h5
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c16783 h t h9 h8 _x23 _x39 _x36 _x16 _x6 h5 _x30 _x29 _x27 _x22)
  have h15 : ¬ p true 1 2 := fun t => c227 h _x27 h9 _x29 t h14 h5
  have h16 : ¬ p true 2 3 := fun t => c155 h _x27 _x22 _x29 t h14 h5
  exact c1555 h _x23 h15 h16 _x36 h2 h11 h13 h10
theorem c16785 (_x40 : p true 4 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x29 : p true 1 3) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 5 6 := fun t => c503 h _x27 _x22 _x29 _x37 _x40 t
  have h2 : ¬ p true 3 5 := fun t => c507 h _x27 _x22 _x29 t _x40 _x41
  have h3 : ¬ p true 1 5 := fun t => c531 h _x27 _x22 t _x40 _x37 _x39
  exact c1555 h _x23 _x28 _x33 _x36 h0 h3 h2 h1
theorem c16786 (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c488 h h3 _x4 t _x15 h0 _x10
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p false 2 4 := fun t => c16784 h t _x23 _x39 _x36 _x16 _x6 _x15 _x30 _x29 _x17 _x27 _x10 _x4 _x22
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c155 h _x27 _x22 _x29 t h7 h5
  have h9 : ¬ p true 1 2 := fun t => c147 h _x27 _x22 t h7 h1 _x39
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : ¬ p true 4 5 := fun t => c16785 h t h9 h8 _x23 _x39 h1 _x36 h5 _x29 _x27 _x22
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c13066 h _x6 _x29 _x23 _x30 _x16 t h11)
  have h14 : ¬ p false 0 3 := fun t => c116 h _x4 t h10 h0 _x10 h12
  have h15 : ¬ p true 3 5 := fun t => c527 h _x27 _x22 h13 t h1 h5
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c16701 h _x23 _x30 t h15 h1 h11 h5 h16 _x27 _x39 _x29 _x22)
  exact c16773 h h17 _x23 h16 _x16 _x6 _x30 _x29 _x27
theorem c16787 (_x42 : p true 5 6) (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 1 5 := fun t => c563 h _x27 _x24 _x37 _x30 t _x42
  have h2 : ¬ p true 4 5 := fun t => c551 h _x27 _x24 _x29 _x30 t _x42
  exact c1541 h _x28 _x33 _x34 _x36 h0 h1 _x38 h2
theorem c16788 (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c488 h h2 _x4 t _x15 h0 _x10
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c78 h _x4 _x2 h0 _x10 _x17 t
  have h6 : ¬ p true 2 6 := fun t => c16775 h _x2 _x6 t _x30 _x29 _x17 _x27 _x10 _x14 _x4 _x22
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : ¬ p false 3 6 := fun t => c16780 h t h6 _x2 _x15 _x29 _x17 _x27 _x10 _x4 _x22
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c16786 h t h9 h6 h5 _x6 _x15 _x30 _x29 _x17 _x27 _x10 _x4 _x22)
  have h11 : ¬ p true 2 3 := fun t => c203 h _x27 h10 t _x29 _x30 h4
  have h12 : ¬ p true 1 2 := fun t => c191 h _x27 h10 t _x29 h7 h4
  have h13 : ¬ p true 2 4 := fun t => c165 h h10 _x22 _x29 h9 h4 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : ¬ p true 3 5 := fun t => c5792 h h14 _x29 t h10
  have h17 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 _x10 h0 h15
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c16787 h t h18 h16 h13 h12 h11 h7 h6 _x30 _x29 _x27
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c1538 h h12 h11 h13 h6 h1 h16 t h19)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c1540 h h12 h11 h13 h6 h1 t h16 h19)
  exact c531 h _x27 _x22 h21 h20 h7 h9
theorem c16789 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h3 : ¬ p false 4 6 := fun t => c488 h _x5 h1 t _x15 h0 h2
  have h4 : ¬ p false 0 3 := fun t => c368 h _x5 t _x18 _x15 h0 h2
  have h5 : ¬ p false 2 4 := fun t => c712 h _x5 h1 t _x15 _x18 _x17
  exact c1030 h _x1 _x2 h4 _x6 _x9 h5 _x16 h3
theorem c16790 (_x6 : ¬ p false 0 6) (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c16758 h t _x17 _x27 _x25 _x1)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c16779 h t _x17 _x27 _x25 _x1)
  have h7 : ¬ p false 4 6 := fun t => c488 h h5 h1 t h6 h0 h2
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c16771 h t _x17 _x27 _x25 _x1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p false 0 2 := fun t => c16788 h t _x6 h6 h10 h3 _x17 _x27 h2 h11 h1 h12
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c203 h _x27 h14 t h3 h10 h8
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c140 h h5 h1 t h16 h0 h2
  have h18 : ¬ p true 3 5 := fun t => c5792 h h16 h3 t h14
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h20 : ¬ p true 2 6 := fun t => c161 h h14 h12 h3 h19 h8 t
  have h21 : ¬ p true 1 2 := fun t => c191 h _x27 h14 t h3 h19 h8
  have h22 : ¬ p false 3 6 := fun t => c16789 h t h17 h13 _x6 h6 h9 h5 _x17 _x25 _x1
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p true 2 4 := fun t => c165 h h14 h12 h3 h23 h8 t
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h24)
  have h26 : ¬ p false 0 3 := fun t => c126 h h1 t _x17 h2 h0 h25
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h26 t)
  have h28 : ¬ p true 5 6 := fun t => c16787 h t h27 h18 h24 h21 h15 h19 h20 h10 h3 _x27
  have h29 : p true 4 5 := Classical.byContradiction (fun t => c1538 h h21 h15 h24 h20 h4 h18 t h28)
  have h30 : p true 1 5 := Classical.byContradiction (fun t => c1540 h h21 h15 h24 h20 h4 t h18 h28)
  exact c531 h _x27 h12 h30 h29 h19 h23
theorem c16791 (_x17 : p false 3 5) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c16758 h t _x17 _x27 _x25 _x1)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c16771 h t _x17 _x27 _x25 _x1
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c16779 h t _x17 _x27 _x25 _x1)
  have h11 : ¬ p false 4 6 := fun t => c488 h h7 h3 t h10 h0 h1
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c16790 h t _x17 _x27 _x25 _x1)
  have h14 : ¬ p false 3 4 := fun t => c718 h h13 h3 t _x17 h2 h10
  have h15 : ¬ p false 4 5 := fun t => c482 h h13 h3 t h1 h0 h10
  have h16 : ¬ p false 0 3 := fun t => c362 h h13 t _x17 h1 h0 h10
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h20 : ¬ p true 5 6 := fun t => c503 h _x27 h4 h5 h17 h18 t
  have h21 : ¬ p true 3 5 := fun t => c507 h _x27 h4 h5 t h18 h12
  have h22 : ¬ p true 1 5 := fun t => c555 h _x27 h19 h5 t h18 h12
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h24 : ¬ p false 2 4 := fun t => c474 h h13 h3 t h0 h1 h23
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h24 t)
  have h26 : ¬ p true 2 6 := fun t => c231 h _x27 h19 h5 h9 h25 t
  have h27 : ¬ p true 2 3 := fun t => c155 h _x27 h4 h5 t h25 h12
  have h28 : ¬ p true 1 2 := fun t => c227 h _x27 h19 h5 t h25 h12
  have h29 : p true 0 2 := Classical.byContradiction (fun t => c1555 h t h28 h27 h26 h6 h22 h21 h20)
  have h30 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h27)
  have h31 : ¬ p true 1 6 := fun t => c215 h _x27 h29 h25 h17 h5 t
  have h32 : ¬ p false 1 6 := fun t => c380 h h13 h7 _x17 h30 h0 t
  exact c11 h h32 h31
theorem c16792 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x18 : p false 3 6) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : ¬ p false 0 2 := fun t => c98 h h1 t h2 h3 _x8 _x16
  have h5 : ¬ p false 0 5 := fun t => c138 h t h1 _x16 _x8 h0 h2
  have h6 : ¬ p false 1 6 := fun t => c852 h t h3 h2 _x13 _x16 _x18
  have h7 : ¬ p false 0 3 := fun t => c112 h h1 t _x8 h3 h2 _x13
  have h8 : ¬ p false 4 6 := fun t => c822 h h3 _x8 _x18 t _x13 h2
  exact c1129 h _x1 h4 h7 h5 h6 _x15 h8 _x21
theorem c16793 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c98 h _x4 t _x14 _x10 _x8 _x16
  have h2 : ¬ p false 0 5 := fun t => c138 h t _x4 _x16 _x8 h0 _x14
  have h3 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 h0 _x14 t
  have h4 : ¬ p false 2 3 := fun t => c120 h _x4 _x3 t _x14 _x10 _x9
  exact c1518 h h1 h4 _x13 _x15 h2 _x17 h3 _x21
theorem c16794 (_x18 : p false 3 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : ¬ p false 0 2 := fun t => c98 h h1 t h2 h3 _x8 _x16
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h7 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p false 5 6 := fun t => c774 h _x9 h0 h2 t _x18 _x16
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p false 2 4 := fun t => c16792 h t h9 _x18 _x16 _x15 _x8 _x25 _x1
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p false 0 3 := fun t => c16793 h t h11 h9 _x16 _x9 _x15 _x8 h7 h3 h2 h1
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c645 h h14 h5 h12 t h10 h8
  have h16 : ¬ p true 4 5 := fun t => c695 h _x27 h14 h8 t h12 h6
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  exact c772 h _x8 h0 h2 h18 h17 _x18
theorem c16795 (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x28 : ¬ p true 1 2) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1288 h _x28 _x29 _x31 _x32 _x25 t _x40 _x41)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1289 h _x28 _x29 _x31 _x32 _x25 t _x40 _x41)
  exact c637 h _x26 _x23 h1 h0 _x39 _x42
theorem c16796 (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 0 5 := fun t => c138 h t h4 _x16 h2 h0 h3
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h12 : ¬ p true 1 2 := fun t => c271 h h6 h10 t h7 h11 h9
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h14 : ¬ p false 0 2 := fun t => c98 h h4 t h3 h13 h2 _x16
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c293 h h15 h10 t h9 h11 h7
  have h17 : ¬ p false 5 6 := fun t => c776 h h2 h0 h3 t _x20 _x16
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1130 h _x1 h14 _x3 h5 t _x15 _x18 h17)
  have h20 : ¬ p false 2 3 := fun t => c850 h h19 h13 h3 t _x16 _x20
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c299 h h6 h10 t h7 h21 h9
  have h23 : ¬ p true 4 5 := fun t => c16319 h t h15 h22 h16 h6 h18 h11 h21 h1 h12 _x29 h7 _x25
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c16795 h t h23 h22 h18 h12 h16 h11 h15 h6 _x29 _x25)
  have h25 : ¬ p true 2 4 := fun t => c735 h _x27 h6 h9 h21 t h24
  have h26 : ¬ p true 3 4 := fun t => c663 h h6 h15 h7 h24 t h9
  exact c1291 h h12 _x29 h16 h22 _x25 h25 h26 h23
theorem c16797 (_x13 : p false 2 4) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : ¬ p false 0 2 := fun t => c98 h h2 t h3 h4 h1 _x16
  have h6 : ¬ p false 0 5 := fun t => c138 h t h2 _x16 h1 h0 h3
  have h7 : ¬ p false 0 3 := fun t => c112 h h2 t h1 h4 h3 _x13
  have h8 : ¬ p false 4 6 := fun t => c16796 h t h7 _x18 _x16 _x15 _x29 _x27 _x25 _x1
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c1127 h _x1 h5 h7 h6 _x15 _x18 h8 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c14340 h h2 _x18 t h3 h8 _x1 _x13 h6 h4 _x15 _x16 h1)
  exact c802 h h10 h1 _x16 _x13 h3 h9
theorem c16798 (_x16 : p false 3 4) (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 5 := fun t => c138 h t h6 _x16 h1 h0 h5
  have h8 : ¬ p false 0 2 := fun t => c98 h h6 t h5 h4 h1 _x16
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : ¬ p false 3 6 := fun t => c16794 h t _x16 _x9 _x15 h1 _x27 _x25 _x1
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c16797 h t h11 _x16 _x15 _x29 _x27 _x25 _x1
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c643 h h9 h10 h14 t h12 h3
  have h16 : ¬ p true 4 5 := fun t => c639 h _x27 h10 h14 t h3 h12
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c16796 h h17 t h11 _x16 _x15 _x29 _x27 _x25 _x1)
  exact c108 h h6 h19 h1 h0 h5 h18
theorem c16799 (_x3 : p false 0 3) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 4 6 := fun t => c192 h h1 _x2 h0 h2 _x18 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c527 h _x27 _x22 t _x38 _x37 h4
  have h6 : ¬ p false 5 6 := fun t => c584 h h1 _x3 _x18 t _x10 _x9
  have h7 : ¬ p false 2 4 := fun t => c112 h h1 _x3 h2 _x10 _x14 t
  have h8 : ¬ p false 4 5 := fun t => c104 h _x3 _x2 _x14 t _x9 h2
  have h9 : ¬ p false 1 6 := fun t => c332 h _x3 _x2 _x14 _x10 t _x18
  have h10 : ¬ p false 2 3 := fun t => c120 h h1 _x3 t _x14 _x10 _x9
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h16 : ¬ p true 1 4 := fun t => c515 h _x27 _x22 t _x37 _x38 h11
  have h17 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 h12 _x36
  have h18 : ¬ p true 0 2 := fun t => c635 h _x27 t h12 _x37 _x38 h11
  have h19 : ¬ p true 0 3 := fun t => c671 h _x27 t h15 h12 h13 h11
  have h20 : ¬ p true 1 2 := fun t => c743 h h14 t h15 _x37 h13 h11
  exact c911 h h18 h19 _x25 h17 h20 _x29 h16 h5
theorem c16800 (_x12 : p false 2 3) (_x18 : p false 3 6) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 h0 _x8 _x18 t
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 0 5 := fun t => c132 h t _x4 _x9 _x8 _x12 _x14
  have h4 : ¬ p false 1 6 := fun t => c208 h _x4 _x2 _x12 _x18 t _x9
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  exact c543 h h5 _x22 h6 h2 _x37 _x38
theorem c16801 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 4 6 := fun t => c192 h h5 _x2 h0 h3 _x18 t
  have h7 : ¬ p false 0 3 := fun t => c16799 h t _x18 _x2 h1 _x9 h2 _x29 h4 _x27 _x10 _x14 _x25 _x22
  have h8 : ¬ p false 2 3 := fun t => c16800 h t _x18 _x2 h1 _x9 h3 h4 _x14 h5 _x22
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c1718 h h7 h8 _x16 _x17 _x6 _x15 h6 t)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c1721 h h7 h8 _x16 _x17 _x6 t _x15 h6)
  exact c456 h h5 _x2 _x14 h9 h10 _x9
theorem c16802 (_x3 : p false 0 3) (_x39 : p true 3 6) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 2 4 := fun t => c112 h h1 _x3 h0 _x10 _x14 t
  have h3 : ¬ p false 4 5 := fun t => c104 h _x3 _x2 _x14 t _x9 h0
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h6 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 h4 _x36
  have h7 : ¬ p true 1 2 := fun t => c147 h _x27 _x22 t h4 _x37 _x39
  have h8 : ¬ p true 1 4 := fun t => c519 h _x27 _x22 t h5 _x38 _x39
  have h9 : ¬ p true 0 2 := fun t => c639 h _x27 t h4 h5 _x38 _x39
  have h10 : ¬ p true 0 3 := fun t => c695 h _x27 t _x38 h5 h4 _x36
  have h11 : ¬ p true 1 5 := fun t => c411 h _x27 _x22 t h5 h4 _x36
  exact c911 h h9 h10 _x25 h6 h7 _x29 h8 h11
theorem c16803 (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p false 5 6 := fun t => c436 h _x4 _x2 h0 _x10 t _x20
  have h4 : ¬ p false 1 6 := fun t => c452 h _x4 _x2 _x14 _x10 t _x20
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c1720 h _x3 t _x16 _x17 _x6 h4 _x15 h3)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h8 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 h6 _x8 _x10 t
  have h9 : ¬ p true 4 5 := fun t => c549 h h1 _x22 h7 h5 t h2
  exact c19 h h8 h9
theorem c16804 (_x26 : p true 0 5) (_x3 : ¬ p false 0 3) (_x39 : p true 3 6) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 4 6 := fun t => c16803 h t _x3 _x2 _x16 _x6 _x15 h2 _x17 _x10 _x14 _x4 _x22
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c527 h _x27 _x22 t h1 h0 h4
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : ¬ p true 2 4 := fun t => c737 h _x27 _x26 h1 h0 t h7
  have h9 : ¬ p true 1 6 := fun t => c543 h _x26 _x22 t h4 h0 h1
  have h10 : ¬ p true 2 5 := fun t => c689 h _x26 h6 h0 h4 h7 t
  have h11 : ¬ p true 0 2 := fun t => c663 h _x26 t h7 h4 h0 h1
  have h12 : ¬ p true 1 4 := fun t => c523 h _x26 _x22 t h4 _x39 h1
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c1191 h _x29 h12 h5 h9 h11 t h8 h10)
  have h15 : ¬ p false 5 6 := fun t => c456 h _x4 _x2 _x14 t h13 _x9
  have h16 : ¬ p true 4 5 := fun t => c741 h _x27 _x26 t h0 h14 h7
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c1718 h _x3 t _x16 _x17 _x6 _x15 h3 h15)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  exact c84 h _x4 _x2 h17 h2 _x10 h18
theorem c16805 (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 3 6 := fun t => c16801 h t _x2 _x16 _x9 _x6 _x15 _x29 _x17 _x27 _x10 _x14 _x25 _x22
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p false 0 3 := fun t => c16802 h t h6 _x2 h0 _x9 h1 _x29 h3 _x27 _x10 _x14 _x25 _x22
  have h8 : ¬ p false 4 6 := fun t => c16803 h t h7 _x2 _x16 _x6 _x15 h2 _x17 _x10 _x14 h4 _x22
  have h9 : ¬ p true 0 5 := fun t => c16804 h t h7 h6 _x2 _x16 _x9 _x6 _x15 _x29 _x17 _x27 _x10 _x14 h4 _x22
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c132 h h10 h4 _x9 h2 t _x14
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1718 h h7 h11 _x16 _x17 _x6 _x15 h8 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c1721 h h7 h11 _x16 _x17 _x6 t _x15 h8)
  exact c456 h h4 _x2 _x14 h12 h13 _x9
theorem c16806 (_x3 : p false 0 3) (_x18 : p false 3 6) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 5 6 := fun t => c584 h _x4 _x3 _x18 t _x10 _x9
  have h1 : ¬ p false 2 4 := fun t => c112 h _x4 _x3 _x8 _x10 _x14 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c635 h _x27 _x23 h3 _x37 _x38 h2
theorem c16807 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 0 5 := fun t => c608 h t _x4 _x20 _x18 _x8 _x10
  have h1 : ¬ p false 2 4 := fun t => c822 h _x10 _x8 _x18 _x20 t _x14
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h h0 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  exact c737 h _x27 h2 _x38 _x37 h3 _x36
theorem c16808 (_x18 : p false 3 6) (_x23 : p true 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 0 3 := fun t => c16806 h t _x18 _x23 h0 _x9 _x8 h2 _x27 _x10 _x14 _x4
  have h4 : ¬ p false 4 6 := fun t => c16807 h t _x18 h0 h1 _x8 h2 _x27 _x10 _x14 _x4
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c663 h t _x23 h1 h5 h0 h2
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c132 h h7 _x4 _x9 _x8 t _x14
  have h9 : ¬ p false 5 6 := fun t => c588 h h7 _x4 _x9 _x8 _x18 t
  exact c1718 h h3 h8 _x16 _x17 _x6 _x15 h4 h9
theorem c16809 (_x3 : p false 0 3) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c112 h _x4 _x3 _x8 _x10 _x14 t
  have h2 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 h0 _x14 t
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  exact c639 h _x27 _x23 h3 h4 _x38 _x39
theorem c16810 (_x5 : ¬ p false 0 5) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c972 h _x1 _x2 _x5 _x6 t _x16 _x17 _x18)
  have h8 : ¬ p true 4 5 := fun t => c659 h h6 h1 h3 h0 h2 t
  have h9 : ¬ p false 4 5 := fun t => c13004 h h5 _x9 _x3 _x5 h4 h7 _x15 _x1 t _x2 _x20 _x8
  exact c19 h h9 h8
theorem c16811 (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h7 : ¬ p true 1 5 := fun t => c293 h h2 h5 t h4 h6 h3
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h9 : ¬ p true 1 4 := fun t => c173 h h2 h5 t h8 h6 h3
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c16810 h t _x20 _x3 _x18 _x2 _x16 _x9 _x6 _x15 _x8 _x17 _x25 _x1)
  have h13 : ¬ p false 2 3 := fun t => c132 h h12 h11 _x9 _x8 t h10
  have h14 : ¬ p false 1 6 := fun t => c486 h h12 h11 _x20 t h0 h10
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 2 4 := fun t => c181 h h1 h5 h16 h3 t h8
  have h18 : ¬ p true 2 5 := fun t => c301 h h1 h5 h16 h3 t h4
  have h19 : ¬ p true 4 6 := fun t => c189 h h2 h5 h16 t h8 h15
  have h20 : ¬ p true 5 6 := fun t => c309 h h2 h5 h16 t h4 h15
  have h21 : ¬ p true 0 5 := fun t => c299 h t h5 h16 h3 h15 h4
  exact c1805 h _x25 h9 h17 h19 h21 h7 h18 h20
theorem c16812 (_x9 : p false 1 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 3 4 := fun t => c16798 h t _x9 _x15 _x29 _x27 _x25 _x1
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c16805 h t h9 _x9 _x6 _x15 _x29 h3 _x27 h5 h6 _x25 h8
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c16808 h t h12 h9 _x9 _x6 _x15 h2 h3 _x27 h5 h6 h7
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c173 h h12 h8 t h10 h14 h1
  have h16 : ¬ p false 0 3 := fun t => c16809 h t h14 h12 h2 h4 _x27 h5 h6 h7
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p false 4 6 := fun t => c16811 h t h16 h13 h11 h9 _x9 _x6 _x15 h2 h3 _x25 _x1
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 1 2 := fun t => c153 h h17 h8 t h1 h19 h10
  have h21 : ¬ p true 0 5 := fun t => c663 h t h12 h1 h19 h10 h4
  have h22 : ¬ p true 2 5 := fun t => c647 h _x27 h12 t h4 h10 h19
  have h23 : ¬ p true 4 5 := fun t => c665 h h17 h12 h1 h19 t h4
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h21)
  have h25 : ¬ p false 2 3 := fun t => c132 h h24 h7 _x9 h2 t h6
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c12 h h25 t)
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c1721 h h16 h25 h9 h3 _x6 t _x15 h18)
  have h28 : ¬ p true 1 6 := fun t => c189 h h12 h8 t h19 h10 h26
  have h29 : ¬ p false 2 4 := fun t => c2090 h h27 h16 t h25 h9 h3 h24 _x9 h0 h7 h6
  have h30 : p true 5 6 := Classical.byContradiction (fun t => c1339 h h20 _x29 h15 h28 h21 h22 h23 t)
  have h31 : p true 2 4 := Classical.byContradiction (fun t => c13 h h29 t)
  exact c635 h _x27 h12 h31 h10 h4 h30
theorem c16813 (_x3 : p false 0 3) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 5 := fun t => c138 h t h2 _x16 _x8 h0 h1
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h6 : ¬ p false 0 2 := fun t => c98 h h2 t h1 h5 _x8 _x16
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 2 4 := fun t => c112 h h2 _x3 _x8 h5 h1 t
  have h10 : ¬ p false 4 5 := fun t => c108 h h2 _x3 _x8 h0 h1 t
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c1024 h _x1 h6 h3 _x6 _x9 h9 h10 t)
  have h13 : ¬ p true 5 6 := fun t => c397 h h4 h8 h7 h11 _x36 t
  have h14 : ¬ p false 5 6 := fun t => c776 h _x8 h0 h1 t h12 _x16
  exact c21 h h14 h13
theorem c16814 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 5 := fun t => c772 h _x8 h0 _x14 t _x20 _x18
  have h2 : ¬ p false 2 4 := fun t => c822 h _x10 _x8 _x18 _x20 t _x14
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  exact c695 h _x27 _x24 _x38 h3 h4 _x36
theorem c16815 (_x41 : p true 4 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 5 := fun t => c571 h _x27 _x24 _x38 t _x30 _x41
  have h1 : ¬ p true 3 4 := fun t => c663 h _x26 _x23 _x36 _x41 t _x38
  have h2 : ¬ p true 4 5 := fun t => c665 h _x24 _x23 _x36 _x41 t _x38
  have h3 : ¬ p true 5 6 := fun t => c525 h _x24 _x22 _x30 _x41 t _x38
  have h4 : ¬ p true 2 5 := fun t => c403 h _x26 _x22 _x30 _x41 _x36 t
  have h5 : ¬ p true 2 3 := fun t => c175 h _x24 _x22 _x30 _x41 _x36 t
  have h6 : ¬ p true 3 6 := fun t => c523 h _x26 _x22 _x30 _x41 t _x38
  exact c1687 h _x29 h5 h1 h6 h0 h4 h2 h3
theorem c16816 (_x16 : p false 3 4) (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c16812 h t _x6 _x15 _x29 _x27 _x25 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 0 5 := fun t => c138 h t h9 _x16 h4 h0 h8
  have h12 : ¬ p false 0 2 := fun t => c98 h h9 t h8 h7 h4 _x16
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p false 0 3 := fun t => c16813 h t _x16 h1 _x6 h3 h4 _x25 _x1
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c16815 h t h16 h14 h13 h2 h3 _x29 h6 _x27 h10
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c16796 h h18 h15 t _x16 _x15 _x29 _x27 _x25 _x1)
  exact c16814 h h18 h19 h16 h3 h4 h6 _x27 h7 h8
theorem c16817 (_x3 : p false 0 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 2 3 := fun t => c171 h _x27 _x22 _x30 _x37 t _x36
  have h2 : ¬ p true 5 6 := fun t => c515 h _x27 _x22 _x30 _x37 _x38 t
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 2 4 := fun t => c112 h _x4 _x3 h3 _x10 _x14 t
  have h5 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 h3 h0 _x14 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 h6 _x36
  have h9 : ¬ p true 3 6 := fun t => c519 h _x27 _x22 _x30 h7 _x38 t
  have h10 : ¬ p true 2 5 := fun t => c399 h _x27 _x22 _x30 h7 t _x36
  have h11 : ¬ p true 0 3 := fun t => c695 h _x27 t _x38 h7 h6 _x36
  have h12 : ¬ p true 1 5 := fun t => c411 h _x27 _x22 t h7 h6 _x36
  exact c1705 h h11 _x29 h1 h9 h8 h12 h10 h2
theorem c16818 (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 4 5 := fun t => c84 h h2 _x2 _x12 _x8 h1 t
  have h4 : ¬ p false 0 5 := fun t => c312 h t _x2 h0 _x8 _x18 _x21
  exact c1018 h _x1 _x3 h4 _x6 _x9 _x16 h3 _x20
theorem c16819 (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c16818 h t _x20 _x18 _x3 _x12 _x21 _x16 _x9 _x6 _x8 _x25 _x1
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c1030 h _x1 h1 _x3 _x6 _x9 t _x16 _x20)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c1028 h _x1 h1 _x3 _x6 _x9 _x16 t _x20)
  exact c760 h _x8 h0 h2 h3 _x21 _x18
theorem c16820 (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x6 : ¬ p false 0 6) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 2 3 := fun t => c171 h _x27 h2 h1 h3 t _x36
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c515 h _x27 h2 h1 h3 h7 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h12 : ¬ p false 4 6 := fun t => c16814 h t _x18 h0 _x36 _x8 h7 _x27 h10 h11
  exact c16819 h h12 _x18 _x1 _x3 h5 h9 _x16 _x9 _x6 _x8 _x25
theorem c16821 (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 1 4 := fun t => c16812 h t _x6 _x15 _x29 _x27 _x25 _x1
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c16816 h t _x6 _x15 _x29 _x27 _x25 _x1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c171 h _x27 h7 h9 h11 t h0
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c16817 h t h11 h9 h0 _x29 h3 _x27 h4 h5 h6 h7
  have h15 : ¬ p false 3 6 := fun t => c16820 h t h14 h10 h8 _x6 h0 h1 _x27 _x25 _x1
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c173 h t h7 h9 h11 h16 h0
  have h18 : ¬ p true 4 5 := fun t => c519 h _x27 h7 h9 t h3 h16
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  exact c84 h h6 h19 h13 h1 h4 h20
theorem c16822 (_x3 : p false 0 3) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 1 4 := fun t => c515 h _x27 _x22 t _x37 _x38 _x42
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 2 4 := fun t => c112 h h3 _x3 h2 _x10 _x14 t
  have h5 : ¬ p false 4 5 := fun t => c108 h h3 _x3 h2 h0 _x14 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 h6 _x36
  have h9 : ¬ p true 0 2 := fun t => c635 h _x27 t h6 _x37 _x38 _x42
  have h10 : ¬ p true 1 2 := fun t => c383 h _x27 _x22 t h6 h7 _x42
  have h11 : ¬ p true 0 3 := fun t => c695 h _x27 t _x38 h7 h6 _x36
  have h12 : ¬ p true 1 5 := fun t => c411 h _x27 _x22 t h7 h6 _x36
  exact c911 h h9 h11 _x25 h8 h10 _x29 h1 h12
theorem c16823 (_x18 : p false 3 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x6 : p false 0 6) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : ¬ p false 0 5 := fun t => c374 h _x6 t h5 h0 _x8 _x18
  have h8 : ¬ p false 0 2 := fun t => c330 h _x6 t h5 h4 _x8 _x18
  have h9 : ¬ p false 4 5 := fun t => c602 h _x6 h6 t h4 _x8 _x18
  have h10 : ¬ p false 2 4 := fun t => c254 h _x6 h6 t h0 _x8 _x18
  have h11 : ¬ p false 4 6 := fun t => c16814 h t _x18 h1 _x36 _x8 h3 _x27 h4 h5
  exact c1032 h _x1 h8 _x3 h7 h10 _x16 h9 h11
theorem c16824 (_x2 : p false 0 2) (_x39 : p true 3 6) (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 h0 _x14 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p false 4 6 := fun t => c450 h _x6 _x2 _x14 _x10 _x9 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c13222 h _x17 _x39 h1 _x15 _x14 _x16 _x9 t _x3 _x2 h5)
  have h8 : ¬ p true 4 5 := fun t => c2332 h h3 h4 h2 h6 t _x39
  have h9 : ¬ p false 4 5 := fun t => c84 h _x4 _x2 h7 _x8 _x10 t
  exact c19 h h9 h8
theorem c16825 (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c16821 h t _x15 _x29 _x27 _x25 _x1)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 3 4 := fun t => c16798 h t _x9 _x15 _x29 _x27 _x25 _x1
  have h11 : ¬ p false 5 6 := fun t => c466 h h1 h8 _x9 h0 h7 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : ¬ p false 0 3 := fun t => c16822 h t h13 h12 h2 _x29 h5 _x27 h6 h7 _x25 h9
  have h15 : ¬ p false 3 6 := fun t => c16823 h t h14 h10 h1 h2 h3 _x27 _x25 _x1
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p false 0 2 := fun t => c16824 h t h16 h14 h10 _x9 h1 _x15 h3 h4 h6 h7 h8
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c635 h _x27 h18 t h12 h5 h13
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c478 h h1 h8 h20 h7 h6 t
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c1130 h _x1 h17 h14 t h21 _x15 h15 h11)
  have h23 : ¬ p false 4 6 := fun t => c494 h h1 h22 h7 h0 _x9 t
  exact c8008 h h10 _x15 h23 h6 h11 h21 h14 h8 h22 h20 h4
theorem c16826 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c16825 h t _x15 _x29 _x27 _x25 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c16821 h t _x15 _x29 _x27 _x25 _x1)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 5 := fun t => c138 h t h8 _x16 h5 h0 h7
  have h11 : ¬ p false 5 6 := fun t => c594 h h3 h8 _x16 h5 h6 t
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : ¬ p true 2 4 := fun t => c397 h h12 h9 h2 t h4 h13
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c254 h h3 h8 h15 h0 h5 t
  exact c16797 h h15 h16 _x16 _x15 _x29 _x27 _x25 _x1
theorem c16827 (_x15 : ¬ p false 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c16821 h t _x15 _x29 _x27 _x25 _x1)
  have h9 : ¬ p false 1 4 := fun t => c16825 h t _x15 _x29 _x27 _x25 _x1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c16826 h t _x15 _x29 _x27 _x25 _x1
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c515 h _x27 h6 h10 h12 h2 t
  have h14 : ¬ p true 2 3 := fun t => c171 h _x27 h6 h10 h12 t h7
  have h15 : ¬ p false 0 3 := fun t => c16817 h t h12 h10 h7 _x29 h2 _x27 h3 h4 h5 h6
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h18 : ¬ p false 3 6 := fun t => c16823 h t h15 h11 h8 h7 h0 _x27 _x25 _x1
  have h19 : ¬ p false 0 2 := fun t => c322 h h8 t h17 h0 h3 h16
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  exact c173 h h21 h6 h10 h12 h20 h7
theorem c16828 (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c16827 h t _x29 _x27 _x25 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : ¬ p false 4 6 := fun t => c808 h h1 h2 _x16 t h3 h4
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 0 2 := fun t => c98 h h7 t h4 h1 h2 _x16
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p false 0 5 := fun t => c138 h t h7 _x16 h2 h0 h4
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h16 : ¬ p false 4 5 := fun t => c16582 h _x16 h8 t h5 _x18 h3 h2 _x25 _x1
  have h17 : ¬ p false 0 3 := fun t => c16809 h t h15 h9 h2 h13 _x27 h1 h4 h7
  have h18 : ¬ p true 1 4 := fun t => c523 h h11 h14 t h6 h15 h13
  have h19 : ¬ p true 2 4 := fun t => c643 h h11 h9 t h6 h15 h13
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h22 : ¬ p true 2 5 := fun t => c653 h h21 h9 t h20 h6 h15
  have h23 : ¬ p true 1 5 := fun t => c533 h h21 h14 t h20 h6 h15
  have h24 : ¬ p true 2 3 := fun t => c631 h h11 h9 t h15 h6 h20
  have h25 : ¬ p true 1 6 := fun t => c545 h h21 h14 t h6 h20 h13
  have h26 : ¬ p true 2 6 := fun t => c665 h h21 h9 t h6 h20 h13
  exact c1187 h _x29 h18 h23 h25 h24 h19 h22 h26
theorem c16829 (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c16827 h t _x29 _x27 _x25 _x1)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 0 5 := fun t => c138 h t h7 _x16 h2 h0 h6
  have h10 : ¬ p false 0 2 := fun t => c98 h h7 t h6 h5 h2 _x16
  have h11 : ¬ p false 4 6 := fun t => c808 h h5 h2 _x16 t h1 h6
  have h12 : ¬ p false 0 6 := fun t => c258 h t h7 _x16 h2 h0 h1
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c16828 h t _x16 _x29 _x27 _x25 _x1)
  have h15 : ¬ p false 1 4 := fun t => c840 h h5 t _x16 h14 h1 h6
  have h16 : ¬ p false 4 5 := fun t => c778 h h5 h0 h1 h14 _x16 t
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c1024 h _x1 h10 h9 h12 h15 t h16 h11)
  have h19 : ¬ p false 5 6 := fun t => c804 h h5 h2 _x16 h18 h1 t
  have h20 : ¬ p false 0 3 := fun t => c112 h h7 t h2 h5 h6 h18
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  exact c525 h h22 h8 h17 h13 h21 h4
theorem c16830 (_x3 : p false 0 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 4 := fun t => c112 h _x4 _x3 _x8 _x10 _x14 t
  have h2 : ¬ p false 3 6 := fun t => c248 h _x4 _x3 t _x15 h0 _x9
  have h3 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 h0 _x15 t
  have h4 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 h0 _x14 t
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h9 : ¬ p false 5 6 := fun t => c16487 h _x3 h5 t h6 _x38 h7 _x10 _x8 _x15
  have h10 : ¬ p true 5 6 := fun t => c2332 h _x37 _x38 t h7 h8 h6
  exact c21 h h9 h10
theorem c16831 (_x36 : p true 2 6) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x24 : p true 0 3) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c665 h _x24 _x23 _x36 t _x40 _x38
  have h1 : ¬ p false 4 6 := fun t => c16814 h t _x18 _x24 _x36 _x8 _x38 _x27 _x10 _x14
  exact c20 h h1 h0
theorem c16832 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 0 3 := fun t => c16830 h t _x9 _x37 _x15 h1 _x38 _x10 _x14 _x4
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : ¬ p false 4 5 := fun t => c820 h _x9 h1 _x18 _x15 _x14 t
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p false 0 2 := fun t => c222 h _x4 t _x15 _x18 h1 _x9
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c16831 h t h7 h5 _x18 h3 h1 _x38 _x27 _x10 _x14
  have h9 : ¬ p false 0 5 := fun t => c488 h t _x4 _x20 _x15 h0 _x10
  have h10 : ¬ p false 2 3 := fun t => c848 h _x10 _x9 _x20 _x18 t _x14
  have h11 : ¬ p false 2 4 := fun t => c822 h _x10 h1 _x18 _x20 t _x14
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h h9 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h15 : ¬ p true 1 2 := fun t => c27 h h12 _x22 t h14 _x37 _x38
  have h16 : ¬ p true 1 5 := fun t => c69 h h7 _x22 t h5 _x37 h13
  have h17 : ¬ p true 1 4 := fun t => c47 h h12 _x22 t h14 h13 _x38
  have h18 : ¬ p true 4 6 := fun t => c735 h _x27 h12 _x38 h13 h14 t
  have h19 : ¬ p true 3 6 := fun t => c739 h _x27 h12 h5 h14 h13 t
  have h20 : ¬ p true 5 6 := fun t => c623 h _x27 h7 h13 _x37 h5 t
  exact c1387 h h15 _x29 h17 h16 h8 h19 h18 h20
theorem c16833 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h3 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c16827 h t _x29 _x27 _x25 _x1)
  have h7 : ¬ p false 3 4 := fun t => c16829 h t _x29 _x27 _x25 _x1
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p false 0 3 := fun t => c16830 h t _x9 h8 h6 h5 h4 h2 h1 h0
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p false 0 6 := fun t => c470 h t h0 _x9 h2 h1 h6
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p false 4 5 := fun t => c820 h _x9 h5 _x18 h6 h1 t
  have h14 : ¬ p false 0 2 := fun t => c222 h h0 t h6 _x18 h5 _x9
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h17 : ¬ p true 2 6 := fun t => c16831 h t h16 h15 _x18 h10 h5 h4 _x27 h2 h1
  have h18 : ¬ p false 4 6 := fun t => c16832 h t _x18 _x9 h8 h6 _x29 h4 _x27 h2 h1 h0 h12
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c16468 h _x18 h8 h18 _x27 h2 h5 h6 t h0 _x1
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c1027 h _x1 h14 h9 h11 t h7 h13 h18)
  have h22 : ¬ p true 1 5 := fun t => c527 h _x27 h12 t h4 h8 h19
  have h23 : ¬ p true 2 3 := fun t => c627 h _x27 h16 t h4 h15 h19
  have h24 : ¬ p true 1 6 := fun t => c545 h h10 h12 t h19 h15 h4
  have h25 : ¬ p false 5 6 := fun t => c824 h _x9 h5 _x18 t h1 h21
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h25 t)
  have h27 : ¬ p true 1 4 := fun t => c515 h _x27 h12 t h8 h4 h26
  have h28 : ¬ p true 2 4 := fun t => c645 h h10 h16 t h19 h26 h4
  exact c1187 h _x29 h27 h22 h24 h23 h28 h20 h17
theorem c16834 (_x2 : p false 0 2) (_x26 : p true 0 5) (_x20 : p false 4 6) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x8 : p false 1 3) (_x38 : p true 3 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c452 h _x4 _x2 _x14 _x10 t _x20
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 2 3 := fun t => c299 h _x26 _x22 h1 _x36 t _x38
  have h3 : ¬ p true 4 5 := fun t => c539 h _x26 _x22 h1 _x39 _x37 t
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  exact c84 h _x4 _x2 h4 _x8 _x10 h5
theorem c16835 (_x20 : p false 4 6) (_x36 : p true 2 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 5 := fun t => c488 h t h6 _x20 _x15 h0 h4
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p false 0 2 := fun t => c16834 h t h9 _x20 _x36 h1 h2 _x8 h3 h4 h5 h6 h7
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c972 h _x1 h10 h8 _x6 t _x16 _x17 _x18)
  have h13 : ¬ p true 4 5 := fun t => c659 h h9 h11 _x36 h1 h2 t
  have h14 : ¬ p false 4 5 := fun t => c798 h h4 _x8 h12 _x15 _x20 t
  exact c19 h h14 h13
theorem c16836 (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x39 : p true 3 6) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x10 : p false 1 5) (_x4 : p false 0 4) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 5 6 := fun t => c464 h _x4 _x2 _x15 t _x10 _x9
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 4 5 := fun t => c2332 h h1 h2 h4 h0 t _x39
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 _x10 h6
  have h8 : ¬ p false 1 6 := fun t => c460 h _x4 _x2 _x15 t _x10 h6
  exact c1719 h _x3 h7 _x16 _x17 _x6 h8 _x20 h3
theorem c16837 (_x36 : p true 2 6) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h7 : ¬ p false 0 3 := fun t => c16830 h t _x9 h6 _x15 _x8 h5 h4 h3 h2
  have h8 : ¬ p false 0 6 := fun t => c470 h t h2 _x9 h4 h3 _x15
  have h9 : ¬ p false 4 6 := fun t => c16835 h t _x36 _x18 h8 _x16 _x15 _x8 _x17 _x25 _x1
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c16836 h t h9 h1 h7 h8 _x9 _x16 _x15 _x8 _x17 h4 h2
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c663 h t h12 _x36 h10 h6 h5
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c132 h h14 h2 _x9 _x8 t h3
  have h16 : ¬ p false 5 6 := fun t => c468 h h14 h2 _x9 h0 _x15 t
  have h17 : ¬ p false 1 6 := fun t => c472 h h14 h2 _x9 t _x15 h3
  exact c1719 h h7 h15 _x16 _x17 h8 h17 h9 h16
theorem c16838 (_x2 : p false 0 2) (_x20 : p false 4 6) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x15 : p false 2 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x25 : ¬ p true 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p false 0 5 := fun t => c488 h t h1 _x20 _x15 h0 _x10
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 0 3 := fun t => c16830 h t _x9 _x37 _x15 h4 _x38 _x10 _x14 h1
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 5 6 := fun t => c464 h h1 _x2 _x15 t _x10 _x9
  have h8 : ¬ p false 1 6 := fun t => c452 h h1 _x2 _x14 _x10 t _x20
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 1 4 := fun t => c515 h _x27 _x22 t _x37 _x38 h9
  have h12 : ¬ p true 4 5 := fun t => c539 h h3 _x22 h10 _x39 _x37 t
  have h13 : ¬ p true 4 6 := fun t => c543 h h3 _x22 h10 t _x37 _x38
  have h14 : ¬ p true 1 2 := fun t => c14540 h h3 _x15 _x10 _x14 _x20 _x27 _x25 h6 h11 _x37 _x29 t
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : ¬ p false 2 3 := fun t => c798 h _x10 h4 t _x15 _x20 h15
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c309 h t _x22 h10 h9 _x38 h17
  have h19 : ¬ p true 2 5 := fun t => c307 h h6 _x22 h10 h9 t h17
  exact c1499 h h18 h14 h19 _x36 _x25 h11 h12 h13
theorem c16839 (_x20 : p false 4 6) (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c16827 h t _x29 _x27 _x25 _x1)
  have h4 : ¬ p false 3 4 := fun t => c16829 h t _x29 _x27 _x25 _x1
  have h5 : ¬ p false 3 6 := fun t => c16833 h t _x9 _x29 _x27 _x25 _x1
  have h6 : ¬ p true 2 6 := fun t => c16837 h t h5 _x9 h4 h3 h2 h1 _x25 _x1
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h13 : ¬ p false 0 3 := fun t => c16830 h t _x9 h12 h3 h2 h11 h10 h9 h8
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p false 0 6 := fun t => c470 h t h8 _x9 h10 h9 h3
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : ¬ p false 0 5 := fun t => c488 h t h8 _x20 h3 h0 h10
  have h18 : p true 0 5 := Classical.byContradiction (fun t => c5 h h17 t)
  have h19 : ¬ p false 0 2 := fun t => c16838 h t _x20 h6 h7 _x9 h12 h3 _x29 h11 _x27 h10 h9 _x25 h16
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c5806 h h15 h19 h4 h5 _x1 h9 _x20 h3 h17 _x9 t)
  have h22 : ¬ p false 5 6 := fun t => c796 h _x9 h2 h21 h9 t _x20
  have h23 : ¬ p false 4 5 := fun t => c798 h h10 h2 h21 h3 _x20 t
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h26 : ¬ p true 1 4 := fun t => c515 h _x27 h16 t h12 h11 h24
  have h27 : ¬ p true 2 4 := fun t => c641 h h14 h20 t h25 h24 h7
  have h28 : ¬ p true 2 5 := fun t => c651 h _x27 h20 t h25 h12 h7
  have h29 : ¬ p true 1 5 := fun t => c531 h _x27 h16 t h25 h12 h7
  have h30 : ¬ p true 1 6 := fun t => c539 h h18 h16 t h7 h12 h25
  have h31 : ¬ p true 2 3 := fun t => c623 h _x27 h20 t h12 h25 h24
  exact c1187 h _x29 h26 h29 h30 h31 h27 h28 h6
theorem c16840 (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c639 h _x27 _x23 t _x40 _x38 _x39
  have h1 : ¬ p true 1 4 := fun t => c519 h _x27 _x22 t _x40 _x38 _x39
  have h2 : ¬ p true 2 3 := fun t => c627 h _x27 _x23 t _x38 _x40 _x41
  have h3 : ¬ p true 1 6 := fun t => c545 h _x24 _x22 t _x41 _x40 _x38
  exact c1187 h _x29 h1 _x31 h3 h2 h0 _x35 _x36
theorem c16841 (_x26 : p true 0 5) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 2 3 := fun t => c625 h _x26 _x23 t _x37 _x41 _x42
  have h1 : ¬ p true 1 6 := fun t => c543 h _x26 _x22 t _x41 _x37 _x38
  exact c1187 h _x29 _x30 _x31 h1 h0 _x34 _x35 _x36
theorem c16842 (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x9 : p false 1 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c132 h _x5 _x4 _x9 _x8 t _x14
  have h2 : ¬ p false 1 6 := fun t => c472 h _x5 _x4 _x9 t _x15 _x14
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c1719 h _x3 h1 _x16 _x17 _x6 h2 _x20 t)
  exact c468 h _x5 _x4 _x9 h0 _x15 h3
theorem c16843 (_x9 : p false 1 4) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c16829 h t _x29 _x27 _x25 _x1
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c16827 h t _x29 _x27 _x25 _x1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 6 := fun t => c470 h t h8 _x9 h6 h7 h2
  have h11 : ¬ p false 0 3 := fun t => c16830 h t _x9 h1 h2 h3 h5 h6 h7 h8
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c16833 h t _x9 _x29 _x27 _x25 _x1
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c16837 h t h13 _x9 h0 h2 h3 h4 _x25 _x1
  have h16 : ¬ p false 4 6 := fun t => c16839 h t _x9 _x29 _x27 _x25 _x1
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p false 0 2 := fun t => c16836 h t h16 h14 h11 h10 _x9 h0 h2 h3 h4 h6 h8
  have h19 : ¬ p true 1 5 := fun t => c527 h _x27 h9 t h5 h1 h17
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : ¬ p true 2 5 := fun t => c647 h _x27 h20 t h5 h1 h17
  have h22 : ¬ p true 4 5 := fun t => c16840 h t h21 h20 h19 h17 h15 h14 h12 _x29 h5 _x27 h9
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h24 : ¬ p false 0 5 := fun t => c16842 h t h16 h11 h10 _x9 h0 h2 h3 h4 h7 h8
  have h25 : p true 0 5 := Classical.byContradiction (fun t => c5 h h24 t)
  have h26 : p false 2 3 := Classical.byContradiction (fun t => c972 h _x1 h18 h24 h10 t h0 h4 h13)
  have h27 : ¬ p true 2 4 := fun t => c643 h h25 h20 t h17 h14 h5
  have h28 : ¬ p true 1 4 := fun t => c523 h h25 h9 t h17 h14 h5
  have h29 : ¬ p false 5 6 := fun t => c800 h _x9 h3 h26 h2 t h23
  have h30 : ¬ p true 5 6 := fun t => c16841 h h25 h27 h28 t h21 h20 h19 h17 h15 h1 _x29 h5 h9
  exact c21 h h29 h30
theorem c16844 (_x18 : p false 3 6) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c16843 h t _x29 _x27 _x25 _x1
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 3 4 := fun t => c16829 h t _x29 _x27 _x25 _x1
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c16817 h t h9 h7 _x36 _x29 h5 _x27 h3 h2 h1 h0
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p false 0 6 := fun t => c16823 h _x18 h10 h8 t _x36 h11 _x27 _x25 _x1
  exact c16820 h _x18 h10 h8 h6 h12 _x36 h11 _x27 _x25 _x1
theorem c16845 (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c16843 h t _x29 _x27 _x25 _x1
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c16829 h t _x29 _x27 _x25 _x1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 2 3 := fun t => c171 h _x27 h9 h1 h3 t _x36
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c16844 h t _x36 _x29 _x27 _x25 _x1
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c519 h _x27 h9 h1 t h6 h13
  have h15 : ¬ p true 0 2 := fun t => c173 h t h9 h1 h3 h13 _x36
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  exact c84 h h8 h17 h11 h4 h7 h16
theorem c16846 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 0 5 := fun t => c488 h t h3 _x20 _x15 h0 h1
  have h5 : ¬ p false 0 2 := fun t => c192 h h3 t h0 _x8 _x18 _x20
  have h6 : ¬ p false 0 3 := fun t => c228 h h3 t _x8 h0 _x15 _x20
  have h7 : ¬ p false 2 4 := fun t => c822 h h1 _x8 _x18 _x20 t h2
  have h8 : ¬ p false 4 5 := fun t => c772 h _x8 h0 h2 t _x20 _x18
  exact c1036 h _x1 h5 h6 h4 _x9 h7 _x16 h8
theorem c16847 (_x2 : p false 0 2) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 4 6 := fun t => c16846 h t _x18 _x9 _x16 _x15 _x8 _x25 _x1
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : ¬ p false 0 6 := fun t => c330 h t _x2 h3 h2 _x8 _x18
  have h5 : ¬ p false 0 3 := fun t => c316 h t _x2 h0 h2 _x21 _x18
  have h6 : ¬ p false 0 5 := fun t => c312 h t _x2 h0 _x8 _x18 _x21
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c1020 h _x1 h5 h6 h4 _x9 t _x16 h1)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c1018 h _x1 h5 h6 h4 _x9 _x16 t h1)
  exact c818 h h2 _x8 _x18 _x15 h7 h8
theorem c16848 (_x3 : p false 0 3) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 0 2 := fun t => c16847 h t _x18 _x21 _x9 _x16 _x15 _x8 _x25 _x1
  have h2 : ¬ p false 4 6 := fun t => c16846 h t _x18 _x9 _x16 _x15 _x8 _x25 _x1
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 0 6 := fun t => c350 h t _x3 _x8 h3 h4 _x15
  have h7 : ¬ p false 4 5 := fun t => c700 h h5 _x3 _x18 _x15 h4 t
  have h8 : ¬ p false 0 5 := fun t => c348 h t _x3 _x8 h0 _x15 _x21
  exact c1023 h _x1 h1 h8 h6 _x9 _x16 h7 h2
theorem c16849 (_x6 : ¬ p false 0 6) (_x3 : ¬ p false 0 3) (_x2 : ¬ p false 0 2) (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1028 h _x1 _x2 _x3 _x6 _x9 _x16 t _x20)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c1030 h _x1 _x2 _x3 _x6 _x9 t _x16 _x20)
  exact c818 h _x10 _x8 _x18 _x15 h1 h0
theorem c16850 (_x18 : p false 3 6) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p false 4 6 := fun t => c16846 h t _x18 _x9 _x16 _x15 _x8 _x25 _x1
  have h5 : ¬ p false 0 2 := fun t => c16847 h t _x18 _x21 _x9 _x16 _x15 _x8 _x25 _x1
  have h6 : ¬ p false 0 3 := fun t => c16848 h t _x18 _x21 _x9 _x16 _x15 _x8 _x25 _x1
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c16849 h t h6 h5 h4 _x18 _x9 _x16 _x15 _x8 h1 _x1)
  have h8 : ¬ p false 4 5 := fun t => c482 h h7 h3 t h1 h0 _x15
  have h9 : ¬ p false 0 5 := fun t => c374 h h7 t h2 h0 _x8 _x18
  exact c1033 h _x1 h5 h6 h9 _x9 _x16 h8 h4
theorem c16851 (_x20 : p false 4 6) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x17 : ¬ p false 3 5) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 6 := fun t => c482 h t h2 _x19 h1 h0 _x15
  have h4 : ¬ p false 0 5 := fun t => c488 h t h2 _x20 _x15 h0 h1
  have h5 : ¬ p false 0 2 := fun t => c436 h h2 t h0 h1 _x21 _x20
  have h6 : ¬ p false 2 3 := fun t => c798 h h1 _x8 t _x15 _x20 _x19
  exact c972 h _x1 h5 h4 h3 h6 _x16 _x17 _x18
theorem c16852 (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x31 : ¬ p true 1 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x30 : p true 1 4) (_x27 : p true 0 6) (_x22 : p true 0 1) : False := by
  have h0 : ¬ p true 1 2 := fun t => c235 h _x27 _x24 _x33 t _x30 _x41
  have h1 : ¬ p true 0 2 := fun t => c177 h t _x22 _x30 _x41 _x39 _x33
  have h2 : ¬ p true 2 4 := fun t => c167 h _x27 _x22 _x30 t _x33 _x39
  exact c1549 h h1 h0 h2 _x36 _x26 _x31 _x40 _x42
theorem c16853 (_x29 : ¬ p true 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c16827 h t _x29 _x27 _x25 _x1)
  have h9 : ¬ p false 3 4 := fun t => c16829 h t _x29 _x27 _x25 _x1
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 1 4 := fun t => c16843 h t _x29 _x27 _x25 _x1
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c515 h _x27 h6 h12 h10 h2 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 2 6 := fun t => c16845 h t _x29 _x27 _x25 _x1
  have h16 : ¬ p false 3 6 := fun t => c16850 h t h14 h11 h9 h8 h7 _x25 _x1
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 4 5 := fun t => c519 h _x27 h6 h12 t h2 h17
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 0 3 := fun t => c108 h h5 t h7 h0 h4 h19
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p false 4 6 := fun t => c16851 h t h19 h16 h14 h9 h8 h7 h1 _x25 _x1
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h22 t)
  have h24 : ¬ p true 1 5 := fun t => c527 h _x27 h6 t h2 h10 h23
  have h25 : ¬ p true 0 5 := fun t => c523 h t h6 h12 h23 h17 h2
  have h26 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h25)
  have h27 : ¬ p true 2 3 := fun t => c16852 h t h25 h24 h23 h21 h18 h17 h15 h13 h12 _x27 h6
  have h28 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h27)
  have h29 : ¬ p false 0 2 := fun t => c84 h h5 t h28 h7 h3 h19
  have h30 : p false 2 4 := Classical.byContradiction (fun t => c15248 h h28 h9 h11 h19 h3 t _x1 h29 h8 h20 h7)
  exact c136 h h26 h5 h30 h28 h7 h3
theorem c16854 (_x8 : p false 1 3) (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c16853 h t _x27 _x25 _x1)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h2 t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c9142 h h10 h0 h2 h8 h1 t h3
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c507 h _x27 h6 h3 h7 t h12
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c482 h h4 h5 h14 h1 h0 t
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p false 3 4 := fun t => c138 h h10 h5 t _x8 h0 h8
  have h18 : ¬ p false 3 6 := fun t => c374 h h4 h10 h8 h0 _x8 t
  have h19 : ¬ p false 0 3 := fun t => c108 h h5 t _x8 h0 h8 h14
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h22 : ¬ p true 0 2 := fun t => c161 h t h6 h3 h20 h12 h16
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c13060 h h21 t h3 _x1 h2)
  have h24 : ¬ p false 0 2 := fun t => c16824 h t h21 h19 h17 h23 h4 h15 _x8 h2 h1 h8 h5
  exact c2 h h24 h22
theorem c16855 (_x16 : p false 3 4) (_x2 : p false 0 2) (_x21 : ¬ p false 5 6) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x6 : p false 0 6) (_x17 : ¬ p false 3 5) (_x10 : p false 1 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 6 := fun t => c482 h _x6 _x4 _x19 _x10 h0 t
  have h2 : ¬ p false 2 3 := fun t => c140 h _x5 _x4 _x16 t h0 _x10
  exact c10466 h _x10 _x8 _x2 h1 _x11 _x21 _x19 _x17 _x16 h0 h2 _x6
theorem c16856 (_x9 : p false 1 4) (_x8 : ¬ p false 1 3) (_x19 : p false 4 5) (_x29 : p true 1 3) (_x17 : ¬ p false 3 5) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t _x29)
  have h2 : ¬ p false 2 6 := fun t => c482 h h1 _x4 _x19 _x10 h0 t
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p false 1 6 := fun t => c484 h h1 _x4 _x19 _x14 h0 t
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c9142 h h6 h0 _x17 _x14 _x10 t _x29
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p false 5 6 := fun t => c466 h h1 _x4 _x9 h0 _x14 t
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 0 2 := fun t => c281 h t _x22 _x29 h8 h10 h3
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c16855 h t h12 h9 _x8 h4 _x19 h6 h1 _x17 _x10 _x4
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c1712 h _x8 t h13 _x17 h4 h2 h7 h9)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c1722 h t _x8 h13 _x17 h4 h2 h7 h9)
  exact c120 h _x4 h15 h14 _x14 _x10 _x9
theorem c16857 (_x27 : p true 0 6) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 3 5 := fun t => c16791 h t _x27 _x25 _x1
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c16853 h t _x27 _x25 _x1)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h5 t h7)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h11 : ¬ p false 4 6 := fun t => c9142 h h10 h0 h5 h2 h1 t h7
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c507 h _x27 h4 h7 h6 t h12
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c16854 h t _x27 _x25 _x1
  have h16 : ¬ p false 1 4 := fun t => c16856 h t h15 h14 h7 h5 h1 h2 h3 h4
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13058 h h16 t h7 h5)
  exact c7985 h h3 h1 h14 h2 h4 h12 h10 h0 h18 h9 h17 h5
theorem c16858 (_x17 : p false 3 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 0 5 := fun t => c138 h t h2 _x16 _x8 h0 h1
  have h4 : ¬ p true 0 6 := fun t => c16857 h t _x25 _x1
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c466 h h5 h2 _x9 h0 h1 t
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h8 : ¬ p false 2 6 := fun t => c470 h h5 h2 _x9 h7 h1 t
  have h9 : ¬ p false 3 6 := fun t => c590 h h5 h2 _x9 h7 _x17 t
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c16528 h _x9 t h6 h3 h9 h8 _x17 _x8 _x25 _x1)
  exact c598 h h5 h2 _x16 _x17 h7 h10
theorem c16859 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x2 : ¬ p false 0 2) (_x5 : ¬ p false 0 5) (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 2 3 := fun t => c250 h _x6 _x4 _x9 h0 t _x18
  have h2 : ¬ p false 4 5 := fun t => c602 h _x6 _x4 t _x10 _x8 _x18
  have h3 : ¬ p false 2 4 := fun t => c254 h _x6 _x4 t h0 _x8 _x18
  exact c1518 h _x2 h1 h3 _x15 _x5 _x17 h2 _x21
theorem c16860 (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 2 4 := fun t => c112 h _x4 _x3 _x8 _x10 _x14 t
  exact c16793 h _x3 h0 _x21 _x16 _x9 _x15 _x8 _x17 _x10 _x14 _x4
theorem c16861 (_x16 : p false 3 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16857 h t _x25 _x1
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : ¬ p false 5 6 := fun t => c466 h h2 h3 _x9 h0 h4 t
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h7 : ¬ p false 2 6 := fun t => c470 h h2 h3 _x9 h6 h4 t
  have h8 : ¬ p false 0 5 := fun t => c138 h t h3 _x16 _x8 h0 h4
  have h9 : ¬ p false 0 2 := fun t => c98 h h3 t h4 h6 _x8 _x16
  have h10 : ¬ p false 3 5 := fun t => c16858 h t _x16 _x9 _x8 _x25 _x1
  have h11 : ¬ p false 3 6 := fun t => c16859 h t h10 h9 h8 h5 h7 _x9 _x8 h2 h6 h3
  have h12 : ¬ p false 0 3 := fun t => c16860 h t h10 _x16 h5 h7 _x9 _x8 h6 h4 h3
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c1127 h _x1 h9 h12 h8 h7 h11 t h5)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c1130 h _x1 h9 h12 h8 t h7 h11 h5)
  have h15 : ¬ p false 2 3 := fun t => c850 h h14 h6 h4 t _x16 h13
  have h16 : ¬ p false 2 4 := fun t => c478 h h2 h3 t h4 h6 h14
  have h17 : ¬ p false 4 5 := fun t => c484 h h2 h3 t h4 h0 h14
  exact c1518 h h9 h15 h16 h7 h8 h10 h17 h5
theorem c16862 (_x18 : p false 3 6) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 h0 _x14 t
  have h2 : ¬ p false 2 6 := fun t => c470 h _x6 _x4 _x9 _x10 _x14 t
  have h3 : ¬ p false 3 5 := fun t => c590 h _x6 _x4 _x9 _x10 t _x18
  have h4 : ¬ p false 0 5 := fun t => c374 h _x6 t _x14 h0 _x8 _x18
  have h5 : ¬ p false 0 2 := fun t => c330 h _x6 t _x14 _x10 _x8 _x18
  exact c16859 h _x18 h3 h5 h4 h1 h2 _x9 _x8 _x6 _x10 _x4
theorem c16863 (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 3 6 := fun t => c16862 h t _x9 _x8 _x6 _x10 _x14 _x4
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p false 2 6 := fun t => c470 h _x6 _x4 _x9 _x10 _x14 t
  have h4 : ¬ p false 3 5 := fun t => c102 h _x4 _x2 _x14 t _x8 _x9
  have h5 : ¬ p false 4 6 := fun t => c450 h _x6 _x2 _x14 _x10 _x9 t
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c16824 h _x2 h1 t _x16 _x9 _x6 h3 _x8 h4 _x10 _x14 _x4)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  exact c16654 h h7 h2 h1 h8 _x6 h6 _x8 _x14 _x4
theorem c16864 (_x17 : p false 3 5) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : ¬ p true 0 6 := fun t => c16857 h t _x25 _x1
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : ¬ p false 3 4 := fun t => c16861 h t _x9 _x8 _x25 _x1
  have h7 : ¬ p false 0 2 := fun t => c16863 h t h6 _x9 _x8 h5 h3 h2 h1
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c16862 h t _x9 _x8 h5 h3 h2 h1
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h12 : ¬ p false 5 6 := fun t => c466 h h5 h1 _x9 h0 h2 t
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p false 2 6 := fun t => c470 h h5 h1 _x9 h3 h2 t
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h17 : ¬ p false 0 3 := fun t => c128 h h1 t _x17 h2 h0 _x9
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p true 4 5 := fun t => c669 h h18 h8 h15 h13 t h11
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c484 h h5 h1 h20 h2 h0 t
  have h22 : ¬ p false 2 4 := fun t => c16165 h t h21 _x17 h20 h3 h7 _x8 h14 h1 _x1
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  exact c185 h h8 h16 h23 h10 h11 h24
theorem c16865 (_x3 : p false 0 3) (_x17 : ¬ p false 3 5) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 3 6 := fun t => c16862 h t _x9 _x8 _x6 _x10 _x14 _x4
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 5 6 := fun t => c466 h _x6 _x4 _x9 h0 _x14 t
  have h5 : ¬ p false 2 6 := fun t => c470 h _x6 _x4 _x9 _x10 _x14 t
  have h6 : ¬ p false 2 4 := fun t => c112 h _x4 _x3 _x8 _x10 _x14 t
  have h7 : ¬ p false 4 5 := fun t => c108 h _x4 _x3 _x8 h0 _x14 t
  have h8 : ¬ p false 2 3 := fun t => c120 h _x4 _x3 t _x14 _x10 _x9
  have h9 : ¬ p true 4 6 := fun t => c16654 h _x3 _x37 h3 t _x6 h1 _x8 _x14 _x4
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c1518 h _x2 h8 h6 h5 t _x17 h7 h4)
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  exact c494 h _x6 h10 _x14 h0 _x9 h11
theorem c16866 (_x9 : p false 1 4) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16857 h t _x25 _x1
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 2 6 := fun t => c470 h h2 h5 _x9 h3 h4 t
  have h8 : ¬ p false 5 6 := fun t => c466 h h2 h5 _x9 h0 h4 t
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : ¬ p false 3 4 := fun t => c16861 h t _x9 _x8 _x25 _x1
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 3 6 := fun t => c16862 h t _x9 _x8 h2 h3 h4 h5
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : ¬ p false 0 2 := fun t => c16863 h t h11 _x9 _x8 h2 h3 h4 h5
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p false 3 5 := fun t => c16864 h t _x9 _x8 _x25 _x1
  have h18 : ¬ p false 0 3 := fun t => c16865 h t h17 h15 h12 _x9 _x8 h2 h3 h4 h5
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 4 5 := fun t => c669 h h19 h16 h9 h10 t h12
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 1 6 := fun t => c484 h h2 h5 h21 h4 h0 t
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c1130 h _x1 h15 h18 t h22 h7 h13 h8)
  have h25 : ¬ p true 2 4 := fun t => c185 h h16 h6 h23 h14 h12 t
  have h26 : ¬ p false 4 6 := fun t => c494 h h2 h24 h4 h0 _x9 t
  have h27 : ¬ p false 2 4 := fun t => c8008 h h11 h7 h26 h3 h8 h22 h18 h5 h24 t h17
  exact c13 h h27 h25
theorem c16867 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : ¬ p false 1 4 := fun t => c16866 h t _x8 _x25 _x1
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p true 0 6 := fun t => c16857 h t _x25 _x1
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 0 5 := fun t => c138 h t h8 _x16 _x8 h0 h7
  have h11 : ¬ p false 0 2 := fun t => c98 h h8 t h7 h6 _x8 _x16
  have h12 : ¬ p false 5 6 := fun t => c594 h h5 h8 _x16 _x8 h6 t
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : ¬ p true 4 5 := fun t => c401 h h13 h9 h3 t h14 h1
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c484 h h5 h8 h16 h7 h0 t
  have h18 : ¬ p false 3 6 := fun t => c602 h h5 h8 h16 h6 _x8 t
  have h19 : ¬ p false 0 3 := fun t => c108 h h8 t _x8 h0 h7 h16
  exact c1130 h _x1 h11 h19 h10 h17 _x15 h18 h12
theorem c16868 (_x17 : p false 3 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p false 5 6 := fun t => c310 h _x6 _x2 h0 _x8 _x17 t
  have h4 : ¬ p true 0 5 := fun t => c16589 h _x2 h1 t h2 _x6 _x17 _x8 _x14 _x4 _x22
  have h5 : ¬ p false 4 5 := fun t => c72 h _x4 _x2 h0 _x8 _x17 t
  have h6 : ¬ p false 1 6 := fun t => c334 h _x6 _x2 _x14 _x17 _x8 t
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c1812 h _x9 t _x16 h5 h6 _x15 _x18 h3)
  exact c134 h h7 _x4 h8 h0 _x8 _x17
theorem c16869 (_x20 : p false 4 6) (_x5 : p false 0 5) (_x18 : ¬ p false 3 6) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c11889 h _x4 _x10 _x18 _x16 _x14 _x2 _x20 h0 t _x6 _x5)
  exact c490 h _x6 _x5 _x10 h0 h1 _x20
theorem c16870 (_x42 : p true 5 6) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x18 : ¬ p false 3 6) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x30 : p true 1 4) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 0 5 := fun t => c517 h t _x22 _x30 h1 h0 _x42
  have h3 : ¬ p true 4 6 := fun t => c2332 h h1 _x38 _x42 t _x40 h0
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  exact c16869 h h5 h4 _x18 _x4 _x6 _x2 _x10 _x16 _x14
theorem c16871 (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 _x8 t
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p true 5 6 := fun t => c16870 h t h4 h1 h2 _x2 _x16 h3 _x6 _x10 _x14 _x4 _x22
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 0 3 := fun t => c346 h _x6 t _x8 h0 _x14 h6
  have h8 : ¬ p false 2 4 := fun t => c474 h _x6 _x4 t h0 _x10 h6
  have h9 : ¬ p false 4 6 := fun t => c436 h _x4 _x2 h0 _x10 h6 t
  have h10 : ¬ p false 2 3 := fun t => c322 h _x6 _x2 t _x8 _x10 h6
  exact c1617 h h7 h10 _x17 h2 _x9 h8 _x19 h9
theorem c16872 (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 _x8 t
  have h4 : ¬ p false 3 5 := fun t => c16868 h t h3 _x2 _x16 _x15 _x9 _x8 _x6 _x14 _x4 _x22
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c16871 h t h4 _x2 _x16 _x9 _x8 _x6 _x10 _x14 _x4 _x22)
  have h6 : ¬ p false 4 6 := fun t => c434 h _x6 _x2 h0 _x10 h5 t
  have h7 : ¬ p false 0 3 := fun t => c108 h _x4 t _x8 h0 _x14 h5
  have h8 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 _x10 h5
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  exact c175 h h10 _x22 h2 h9 h1 h11
theorem c16873 (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 1 4 := fun t => c16866 h t _x8 _x25 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p true 0 6 := fun t => c16857 h t _x25 _x1
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p false 3 4 := fun t => c16867 h t _x15 _x8 _x25 _x1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p false 0 2 := fun t => c16872 h t h10 _x15 h1 _x8 h4 h5 h6 h7 h8
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c173 h h13 h8 h2 h11 t h9
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c374 h h4 t h6 h0 _x8 h15
  have h17 : ¬ p false 4 5 := fun t => c602 h h4 h7 t h5 _x8 h15
  have h18 : ¬ p false 2 4 := fun t => c254 h h4 h7 t h0 _x8 h15
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c1036 h _x1 h12 t h16 h1 h18 h10 h17)
  have h21 : ¬ p true 5 6 := fun t => c401 h h13 h8 h2 h19 t h9
  have h22 : ¬ p false 5 6 := fun t => c346 h h4 h20 _x8 h0 h6 t
  exact c21 h h22 h21
theorem c16874 (_x2 : p false 0 2) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x22 : p true 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p false 3 4 := fun t => c258 h _x6 _x4 t _x8 h0 _x15
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h3 : ¬ p false 4 5 := fun t => c482 h _x6 _x4 t _x10 h0 _x15
  have h4 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 _x8 t
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c16871 h h3 t _x2 h1 _x9 _x8 _x6 _x10 _x14 _x4 _x22)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : ¬ p false 0 5 := fun t => c378 h _x6 t h5 _x8 h0 _x15
  have h8 : ¬ p true 0 5 := fun t => c16589 h _x2 h6 t h2 _x6 h5 _x8 _x14 _x4 _x22
  exact c5 h h7 h8
theorem c16875 (_x18 : p false 3 6) (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : ¬ p true 0 6 := fun t => c16857 h t _x25 _x1
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c16866 h t _x8 _x25 _x1
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c16873 h t _x8 _x25 _x1)
  have h9 : ¬ p false 0 2 := fun t => c16874 h t h8 h7 _x8 h6 h4 h3 h2 h1
  have h10 : ¬ p false 0 3 := fun t => c350 h h6 t _x8 h4 h3 h8
  have h11 : ¬ p false 4 5 := fun t => c482 h h6 h2 t h4 h0 h8
  have h12 : ¬ p false 3 4 := fun t => c258 h h6 h2 t _x8 h0 h8
  have h13 : ¬ p false 4 6 := fun t => c16846 h t _x18 h7 h12 h8 _x8 _x25 _x1
  have h14 : ¬ p false 0 5 := fun t => c374 h h6 t h3 h0 _x8 _x18
  have h15 : ¬ p false 2 4 := fun t => c254 h h6 h2 t h0 _x8 _x18
  exact c1034 h _x1 h9 h10 h14 h7 h15 h11 h13
theorem c16876 (_x8 : p false 1 3) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16857 h t _x25 _x1
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 1 4 := fun t => c16866 h t _x8 _x25 _x1
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c16873 h t _x8 _x25 _x1)
  have h10 : ¬ p false 3 4 := fun t => c258 h h2 h5 t _x8 h0 h9
  have h11 : ¬ p false 4 5 := fun t => c482 h h2 h5 t h3 h0 h9
  have h12 : ¬ p false 0 3 := fun t => c350 h h2 t _x8 h3 h4 h9
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p false 0 2 := fun t => c16874 h t h9 h7 _x8 h2 h3 h4 h5 h6
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p false 3 6 := fun t => c16875 h t _x8 _x25 _x1
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c521 h h14 h6 h8 h13 t h18
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 2 4 := fun t => c474 h h2 h5 t h0 h3 h20
  have h22 : ¬ p false 2 3 := fun t => c15241 h h10 t h7 h11 h3 h21 _x1 h15 h9 h12 _x8
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c1036 h _x1 h15 h12 t h7 h21 h10 h11)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : ¬ p false 4 6 := fun t => c488 h h23 h5 t h9 h0 h3
  have h26 : ¬ p true 4 6 := fun t => c177 h h16 h6 h8 t h18 h24
  exact c20 h h25 h26
theorem c16877 (_x16 : p false 3 4) (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : ¬ p true 0 6 := fun t => c16857 h t _x25 _x1
  have h2 : ¬ p false 1 3 := fun t => c16876 h t _x25 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h1 h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h1 h3)
  have h8 : ¬ p false 1 4 := fun t => c128 h h6 h7 h4 h5 h0 t
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h1)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h11 : ¬ p false 2 6 := fun t => c362 h h9 h7 h4 h10 h0 t
  have h12 : ¬ p false 1 6 := fun t => c364 h h9 h7 h4 h5 h0 t
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c11192 h t h1 h3
  have h16 : ¬ p false 0 2 := fun t => c78 h h6 t h0 h10 h4 _x16
  have h17 : ¬ p false 2 3 := fun t => c140 h h14 h6 _x16 t h0 h10
  exact c1180 h _x1 h2 h8 h12 h16 h17 h15 h11
theorem c16878 (_x2 : p false 0 2) (_x35 : ¬ p true 2 5) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x11 : ¬ p false 1 6) (_x34 : p true 2 4) (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x29 : p true 1 3) (_x6 : p false 0 6) (_x10 : p false 1 5) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p false 2 6 := fun t => c362 h _x6 _x3 _x17 _x10 h0 t
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c314 h _x6 _x2 h0 _x10 _x17 t
  have h9 : ¬ p false 4 6 := fun t => c11885 h _x10 h8 _x11 _x16 _x9 _x4 _x2 t h0 _x13 _x6 h7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h12 : ¬ p true 2 3 := fun t => c4474 h t _x29 _x35 h10 h1 h5 h11 h4 _x34 h2
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c116 h _x4 _x3 h13 h0 _x10 t
  have h15 : ¬ p false 5 6 := fun t => c354 h _x6 _x3 h13 h0 _x10 t
  exact c1812 h _x9 _x13 _x16 h14 _x11 h3 h8 h15
theorem c16879 (_x25 : ¬ p true 0 4) (_x1 : ¬ p false 0 1) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c16095 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c16521 h t _x25 _x1)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c16708 h t _x25 _x1)
  have h5 : ¬ p true 0 6 := fun t => c16857 h t _x25 _x1
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c16876 h t _x25 _x1
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h5 h8)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t h5 h8
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h5 h8)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h5 h8)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h5 h8)
  have h14 : ¬ p false 1 6 := fun t => c364 h h6 h12 h9 h3 h0 t
  have h15 : ¬ p false 2 6 := fun t => c362 h h6 h12 h9 h4 h0 t
  have h16 : ¬ p false 1 4 := fun t => c128 h h2 h12 h9 h3 h0 t
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h20 : ¬ p false 3 4 := fun t => c16877 h t _x25 _x1
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : ¬ p true 2 5 := fun t => c807 h h17 h8 h21 h11 t h18
  have h23 : ¬ p false 0 2 := fun t => c16878 h t h22 h20 h16 h14 h13 h12 h10 h9 h8 h6 h4 h2
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c1180 h _x1 h7 h16 h14 h23 t h10 h15)
  have h26 : ¬ p true 4 6 := fun t => c161 h h24 h1 h8 h21 t h18
  have h27 : ¬ p false 4 6 := fun t => c9913 h h2 h3 h25 h24 h19 h12 h1 h9 h11 t
  exact c20 h h27 h26
end A5.SevenCert
