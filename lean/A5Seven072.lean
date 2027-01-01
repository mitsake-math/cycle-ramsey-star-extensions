import A5Seven071
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c15661 (_x12 : p false 2 3) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h4 : ¬ p false 1 4 := fun t => c522 h h2 h3 t _x20 _x18 _x17
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p false 2 4 := fun t => c642 h h2 _x2 t _x20 _x18 _x17
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 4 5 := fun t => c630 h h2 _x2 _x12 _x18 _x20 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c15660 h t h11 h5 h7 _x27 _x2 h8 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c624 h h2 _x2 _x12 t _x20 h13
  have h15 : ¬ p false 0 4 := fun t => c628 h t _x2 _x12 _x17 h13 _x20
  have h16 : ¬ p false 1 6 := fun t => c308 h _x2 h3 t h13 _x17 _x12
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c1266 h _x7 t _x10 h16 h15 h6 h14 h10)
  have h20 : ¬ p true 2 6 := fun t => c259 h _x27 h18 h17 h0 h9 t
  have h21 : ¬ p false 2 6 := fun t => c280 h _x2 h3 h19 _x17 h13 t
  exact c15 h h21 h20
theorem c15662 (_x42 : p true 5 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x31 : p true 1 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 4 := fun t => c475 h _x27 t _x34 _x28 _x31 _x42
  have h1 : ¬ p true 0 3 := fun t => c355 h _x27 t _x33 _x28 _x31 _x42
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  exact c4881 h h2 h3 _x1 _x2
theorem c15663 (_x4 : p false 0 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c642 h h5 _x2 t _x20 _x18 _x17
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p false 2 3 := fun t => c15661 h t _x20 _x27 _x2 _x17 _x18 _x10 _x7
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c15662 h t h9 h7 _x27 _x2 h2 h1 h0
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c522 h h5 h2 t _x20 _x18 _x17
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c4881 h _x4 t h2 _x2
  have h15 : ¬ p false 1 3 := fun t => c508 h _x4 h2 t _x17 h11 _x20
  have h16 : ¬ p false 2 5 := fun t => c648 h _x4 _x2 t _x17 _x18 _x20
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h18 : ¬ p false 4 5 := fun t => c11591 h _x4 _x18 h12 h16 h15 h8 _x20 h2 _x2 t _x17 h6
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h20 : ¬ p true 1 6 := fun t => c359 h _x27 h17 h9 h19 h1 t
  have h21 : ¬ p true 4 6 := fun t => c235 h _x27 h17 h9 h0 h13 t
  have h22 : ¬ p true 2 6 := fun t => c231 h _x27 h17 h3 h13 h7 t
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h25 : ¬ p true 3 4 := fun t => c3645 h h1 h23 h0 h19 t h9 h7 h21 h20 h3 h10 h22
  have h26 : ¬ p false 3 4 := fun t => c546 h _x4 h2 h24 h11 _x17 t
  exact c16 h h26 h25
theorem c15664 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 2 4 := fun t => c642 h h4 _x2 t _x20 _x18 _x17
  have h7 : ¬ p false 1 4 := fun t => c522 h h4 h0 t _x20 _x18 _x17
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : ¬ p false 2 3 := fun t => c15661 h t _x20 _x27 _x2 _x17 _x18 _x10 _x7
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c15662 h t h11 h8 _x27 _x2 h0 h1 h5
  have h13 : ¬ p false 0 4 := fun t => c15663 h t _x20 _x27 _x2 _x17 _x18 _x10 _x7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c255 h _x27 h14 h8 h5 h2 t
  have h16 : ¬ p true 2 6 := fun t => c253 h _x27 h14 h9 h2 h11 t
  have h17 : ¬ p true 1 6 := fun t => c257 h _x27 h14 h8 h11 h2 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 3 4 := fun t => c662 h h4 _x2 h18 _x20 t _x17
  have h21 : ¬ p false 2 5 := fun t => c304 h _x2 h0 h19 _x18 _x17 t
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h24 : ¬ p true 0 1 := fun t => c59 h h14 t h1 h23 h11 h22
  have h25 : ¬ p true 0 2 := fun t => c99 h h14 t h23 h1 h2 h22
  exact c3610 h h3 h25 h24 h9 h15 h17 h1 h11 h12 h16 h23
theorem c15665 (_x4 : p false 0 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c46 h h3 h0 t _x13 _x12 _x17
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c15664 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h7 : ¬ p false 0 3 := fun t => c4881 h _x4 t h0 _x2
  have h8 : ¬ p false 2 6 := fun t => c712 h h3 _x4 _x13 t _x18 _x17
  have h9 : ¬ p false 5 6 := fun t => c708 h h3 _x4 _x13 _x12 _x18 t
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h11 : ¬ p true 4 5 := fun t => c551 h _x27 h10 h1 h5 t _x42
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 6 := fun t => c638 h t _x2 _x13 h12 _x17 _x18
  have h14 : ¬ p false 1 3 := fun t => c44 h _x2 h0 t _x17 h12 _x13
  exact c1364 h _x7 h14 h4 _x10 h13 h8 h6 h9
theorem c15666 (_x34 : ¬ p true 2 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15664 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p false 1 4 := fun t => c46 h h6 h2 t h8 _x12 _x17
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p false 0 4 := fun t => c15665 h t h8 _x12 _x42 _x27 _x2 _x17 _x18 _x10 _x7
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c595 h _x27 h12 t h4 h3 _x42
  have h14 : ¬ p true 3 5 := fun t => c587 h _x27 h12 h10 h4 t _x42
  have h15 : ¬ p true 2 5 := fun t => c467 h _x27 h12 h10 h7 t _x42
  have h16 : ¬ p true 0 3 := fun t => c557 h h12 t h4 h3 _x42 h1
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h20 : ¬ p false 0 6 := fun t => c732 h t h6 h18 h8 h17 _x18
  have h21 : ¬ p false 5 6 := fun t => c636 h h6 _x2 h8 h17 _x18 t
  have h22 : ¬ p false 1 3 := fun t => c38 h h6 h2 t h17 h8 h18
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c1364 h _x7 h22 h9 _x10 h20 t h0 h21)
  have h24 : ¬ p false 4 5 := fun t => c698 h h6 h19 _x18 h23 h8 t
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h26 : ¬ p true 3 6 := fun t => c603 h _x27 h12 h25 h3 h4 t
  have h27 : ¬ p true 2 6 := fun t => c483 h _x27 h12 h25 h3 h7 t
  exact c9947 h _x34 h15 h27 h14 h16 h13 _x27 _x42 h10 h26 h25
theorem c15667 (_x34 : p true 2 4) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 0 3 := fun t => c227 h _x27 t h2 h3 _x34 _x41
  have h5 : ¬ p true 0 4 := fun t => c475 h _x27 t _x34 h3 h1 _x42
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  exact c4881 h h7 h6 h0 _x2
theorem c15668 (_x36 : p true 2 6) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x24 : ¬ p true 0 3) (_x23 : ¬ p true 0 2) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 4 5 := fun t => c483 h _x27 _x25 t _x31 h2 _x36
  have h4 : ¬ p true 0 1 := fun t => c157 h _x25 t h0 _x33 _x36 _x41
  have h5 : ¬ p true 1 4 := fun t => c253 h _x27 _x25 t h0 _x33 _x36
  exact c1061 h h4 _x23 _x24 h1 h5 _x34 _x37 h3
theorem c15669 (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15664 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 2 4 := fun t => c15667 h t _x42 h1 _x27 _x2 _x10 _x7
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c15666 h h8 t _x42 _x27 _x2 _x17 _x18 _x10 _x7
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c323 h _x27 t h11 h4 h3 _x42
  have h13 : ¬ p true 0 3 := fun t => c355 h _x27 t h11 h7 h3 _x42
  have h14 : ¬ p true 3 4 := fun t => c745 h h3 h7 h11 t h1 _x42
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 0 4 := fun t => c4881 h t h15 h2 _x2
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c15668 h t h17 h14 h13 h12 h11 h8 h1 _x27 h3 _x7
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c168 h h15 h2 t h9 h19 _x18
  have h21 : ¬ p false 4 5 := fun t => c698 h h6 h15 _x18 h19 h9 t
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h24 : ¬ p true 3 5 := fun t => c749 h h22 h7 h11 t _x42 h1
  have h25 : ¬ p true 2 5 := fun t => c797 h h22 h4 h11 t _x42 h1
  have h26 : ¬ p true 3 6 := fun t => c251 h _x27 h17 h22 h7 h11 t
  exact c9947 h h8 h25 h18 h24 h13 h14 _x27 _x42 h22 h26 h23
theorem c15670 (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x20 : ¬ p false 4 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 0 4 := fun t => c708 h h8 t _x13 h1 _x18 h2
  have h11 : ¬ p false 3 4 := fun t => c636 h h8 _x2 _x13 t _x18 h2
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : ¬ p true 2 6 := fun t => c259 h _x27 h12 h13 h6 h9 t
  have h15 : ¬ p true 0 2 := fun t => c191 h _x27 t h9 h6 h13 h3
  have h16 : ¬ p true 3 5 := fun t => c599 h _x27 h12 h13 t h5 h0
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h18 : ¬ p true 0 3 := fun t => c15577 h t _x42 h14 _x33 h16 h15 _x27 h3 h5 _x7
  have h19 : ¬ p false 1 3 := fun t => c276 h h8 h4 t h1 h17 h2
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c1263 h _x7 h19 _x10 _x11 h10 h11 t _x20)
  exact c640 h h20 _x2 _x13 h21 h2 _x18
theorem c15671 (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15669 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c15664 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : ¬ p false 1 6 := fun t => c308 h _x2 h4 t h1 _x17 h10
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c15670 h t h11 _x33 h0 h2 _x27 _x2 _x18 _x10 _x7
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c227 h _x27 t h6 h9 h14 h3
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c4881 h t h16 h4 _x2
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c255 h _x27 h18 h14 h9 h6 t
  have h20 : ¬ p true 2 5 := fun t => c479 h _x27 h18 h14 t h5 h12
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 1 3 := fun t => c284 h _x2 h4 t _x18 h1 h21
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c7498 h h11 _x7 h22 h17 h16 _x10 h21 _x2 t h1 h13)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c1265 h _x7 h22 _x10 h11 h17 h13 t h2)
  have h25 : ¬ p false 2 6 := fun t => c658 h h8 _x2 t _x18 h24 h23
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c15 h h25 t)
  have h27 : ¬ p true 4 5 := fun t => c483 h _x27 h18 t h5 h9 h26
  have h28 : ¬ p true 3 4 := fun t => c259 h _x27 h18 t h6 h9 h26
  exact c1693 h h15 _x33 h28 h19 h7 h20 h27 h0
theorem c15672 (_x12 : p false 2 3) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c636 h h2 _x2 _x13 t _x18 _x21
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t _x21 _x17 _x12
  have h7 : ¬ p false 0 4 := fun t => c708 h h2 t _x13 _x12 _x18 _x21
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  exact c261 h _x27 h9 h4 _x33 h5 h8
theorem c15673 (_x4 : p false 0 4) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : ¬ p true 5 6 := fun t => c15669 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c15671 h t _x27 _x2 _x17 _x18 _x10 _x7)
  have h4 : ¬ p false 2 3 := fun t => c15672 h t _x13 h3 h2 _x27 _x2 _x17 _x18 h0 _x7
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c636 h h7 _x2 _x13 t _x18 h2
  have h9 : ¬ p false 4 6 := fun t => c15664 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p false 0 3 := fun t => c4881 h _x4 t h0 _x2
  have h14 : ¬ p false 2 6 := fun t => c712 h h7 _x4 _x13 t _x18 _x17
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : ¬ p true 1 4 := fun t => c235 h _x27 h15 h3 h12 t h10
  have h18 : ¬ p true 4 5 := fun t => c555 h _x27 h15 h5 h11 t h10
  have h19 : ¬ p true 2 5 := fun t => c351 h _x27 h15 h5 h11 t h16
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h23 : ¬ p false 1 6 := fun t => c830 h t h20 _x13 h22 _x17 _x18
  have h24 : ¬ p false 1 3 := fun t => c102 h _x4 _x2 h22 _x17 t h20
  have h25 : ¬ p false 0 6 := fun t => c638 h t _x2 _x13 h21 _x17 _x18
  exact c1736 h h13 h24 h4 h8 h25 h23 h14 h9
theorem c15674 (_x13 : p false 2 4) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c15671 h t _x27 _x2 _x17 _x18 _x10 _x7)
  have h1 : ¬ p true 5 6 := fun t => c15669 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c15664 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 3 4 := fun t => c636 h h9 _x2 _x13 t _x18 h2
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c143 h _x27 t h10 h0 h12 h4
  have h14 : ¬ p true 0 2 := fun t => c191 h _x27 t h10 h7 h12 h4
  have h15 : ¬ p false 0 4 := fun t => c15673 h t _x13 _x27 _x2 _x17 _x18 _x10 _x7
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c261 h _x27 h16 h12 h0 h10 t
  have h18 : ¬ p true 2 6 := fun t => c259 h _x27 h16 h12 h7 h10 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 2 5 := fun t => c304 h _x2 h5 h19 _x18 _x17 t
  have h21 : ¬ p false 4 5 := fun t => c428 h _x2 h5 h19 h2 t _x13
  have h22 : ¬ p false 1 4 := fun t => c444 h h9 _x2 _x13 t h19 h2
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h22 t)
  have h26 : ¬ p true 3 6 := fun t => c723 h _x27 h16 h24 h23 h0 t
  exact c3610 h h8 h14 h13 h25 h26 h17 h6 h0 h1 h18 h23
theorem c15675 (_x30 : p true 1 4) (_x35 : p true 2 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 0 2 := fun t => c203 h _x27 t _x33 _x29 _x30 _x41
  have h2 : ¬ p true 2 6 := fun t => c253 h _x27 _x25 _x30 _x29 _x33 t
  exact c3610 h h0 h1 _x22 _x30 _x39 _x32 _x31 _x33 _x42 h2 _x35
theorem c15676 (_x27 : p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 4 6 := fun t => c15664 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c15669 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c15671 h t _x27 _x2 _x17 _x18 _x10 _x7)
  have h10 : ¬ p false 2 4 := fun t => c15674 h t _x27 _x2 _x17 _x18 _x10 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c227 h _x27 t h2 h4 h11 h6
  have h13 : ¬ p true 0 1 := fun t => c155 h _x27 t h2 h9 h11 h6
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h15 : ¬ p false 0 4 := fun t => c4881 h t h14 h0 _x2
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c255 h _x27 h16 h11 h4 h2 t
  have h18 : ¬ p true 1 6 := fun t => c257 h _x27 h16 h11 h9 h2 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h20 : ¬ p false 2 5 := fun t => c304 h _x2 h0 h19 _x18 _x17 t
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h22 : ¬ p true 1 4 := fun t => c15675 h t h21 h18 h17 h16 h13 h9 h7 h6 _x27 h1 h2
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h22)
  have h24 : ¬ p false 4 5 := fun t => c520 h h14 h0 h23 t h8 _x18
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h26 : ¬ p true 0 2 := fun t => c85 h h16 t h9 h2 h1 h25
  have h27 : ¬ p true 2 6 := fun t => c799 h h1 h2 h9 t h6 h25
  exact c1155 h h13 h26 h12 h3 h18 h27 h17 h7
theorem c15677 (_x20 : p false 4 6) (_x42 : p true 5 6) (_x27 : ¬ p true 0 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 _x27 h0)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 2 6 := fun t => c12028 h t _x20 _x7 _x27 h0
  have h5 : ¬ p false 3 4 := fun t => c646 h h3 _x2 h2 _x17 t _x20
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  exact c805 h _x31 h0 h7 h1 h6 _x42
theorem c15678 (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x23 : ¬ p true 0 2) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x27 : ¬ p true 0 6) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 h0)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 h0)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 6 := fun t => c761 h h0 h3 h1 h2 _x42 t
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h6 : ¬ p true 0 1 := fun t => c393 h _x25 t h3 _x36 _x42 h2
  have h7 : ¬ p true 3 4 := fun t => c805 h _x31 h0 t h1 _x36 _x42
  exact c997 h h6 _x23 h5 _x27 _x33 h7 _x38 h4
theorem c15679 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c15676 h t _x2 _x17 _x18 _x10 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h1)
  have h4 : ¬ p false 0 4 := fun t => c4881 h t h3 h0 _x2
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h1)
  have h7 : ¬ p false 1 6 := fun t => c304 h _x2 h0 t _x18 _x17 h6
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h2 h1)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h1)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t h2 h1
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p true 0 2 := fun t => c441 h h5 t h16 h8 _x42 h10
  have h18 : ¬ p false 4 6 := fun t => c15677 h t _x42 h2 _x2 _x17 h13 _x7
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c765 h h1 h16 h9 h19 _x42 t
  have h21 : ¬ p true 2 6 := fun t => c15678 h t h20 h17 _x42 _x33 h5 h2 h13 _x7
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h23 : ¬ p false 1 3 := fun t => c282 h h15 h0 t _x18 h22 h6
  have h24 : ¬ p false 3 4 := fun t => c7031 h h3 h11 h6 _x10 t h18 h22 h0 _x7 _x17 h12
  exact c1265 h _x7 h23 _x10 h7 h4 h11 h24 h18
theorem c15680 (_x33 : ¬ p true 2 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c15676 h t _x2 _x17 _x18 _x10 _x7
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h1)
  have h4 : ¬ p false 0 4 := fun t => c4881 h t h3 h0 _x2
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h1)
  have h6 : ¬ p false 1 6 := fun t => c304 h _x2 h0 t _x18 _x17 h5
  have h7 : ¬ p false 2 4 := fun t => c11192 h t h2 h1
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p true 5 6 := fun t => c15679 h t _x33 _x2 _x17 _x18 _x10 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 1 3 := fun t => c284 h _x2 h0 t _x18 h13 h5
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c7498 h h6 _x7 h14 h4 h3 _x10 h5 _x2 t h13 h7)
  have h16 : ¬ p false 4 6 := fun t => c630 h h10 _x2 h11 _x18 t h15
  have h17 : ¬ p false 3 4 := fun t => c650 h h8 _x2 h5 h15 t _x18
  exact c1265 h _x7 h14 _x10 h6 h4 h7 h17 h16
theorem c15681 (_x2 : p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 6 := fun t => c15676 h t _x2 _x17 _x18 _x10 _x7
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h2 h1)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t h2 h1
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h2 h1)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h2 h1)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h2 h1)
  have h9 : ¬ p false 1 6 := fun t => c304 h _x2 h0 t _x18 _x17 h4
  have h10 : ¬ p false 0 4 := fun t => c4881 h t h7 h0 _x2
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c15680 h t _x2 _x17 _x18 _x10 _x7)
  have h13 : ¬ p true 5 6 := fun t => c791 h h11 h1 h12 h8 h6 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c284 h _x2 h0 t _x18 h14 h4
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c7498 h h9 _x7 h15 h10 h7 _x10 h4 _x2 t h14 h5)
  have h17 : ¬ p false 3 4 := fun t => c650 h h3 _x2 h4 h16 t _x18
  have h18 : ¬ p false 4 6 := fun t => c652 h h7 _x2 h4 h16 t _x18
  exact c1265 h _x7 h15 _x10 h9 h10 h5 h17 h18
theorem c15682 (_x4 : p false 0 4) (_x40 : ¬ p true 4 5) (_x30 : p true 1 4) (_x20 : p false 4 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c443 h _x27 _x23 t _x30 _x31 _x42
  have h1 : ¬ p true 2 3 := fun t => c323 h _x27 _x23 t _x29 _x31 _x42
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 2 6 := fun t => c726 h h4 _x4 _x20 t h2 _x17
  have h6 : ¬ p false 2 5 := fun t => c728 h h4 _x4 _x20 _x18 h2 t
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : ¬ p true 0 4 := fun t => c465 h t _x23 h7 _x42 _x31 _x30
  have h10 : ¬ p true 0 3 := fun t => c345 h t _x23 h7 _x42 _x31 _x29
  have h11 : ¬ p true 3 6 := fun t => c331 h _x27 _x23 h8 _x31 _x29 t
  exact c15530 h h0 h9 h1 h10 h11 h8 _x40 _x38 _x23 _x27 _x31
theorem c15683 (_x20 : p false 4 6) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 2 3 := fun t => c323 h _x27 h3 t h0 h1 _x42
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 5 := fun t => c311 h _x27 h3 h6 h0 t _x42
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c522 h h10 h8 t _x20 _x18 _x17
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c431 h _x27 h3 h6 h12 t _x42
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c15682 h t h13 h12 _x20 h7 _x42 _x27 h3 _x17 _x18 h1 h0
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p false 2 6 := fun t => c15554 h _x42 t h15 h2 _x27 _x20 h14 _x17 h5 _x10 _x7
  have h18 : ¬ p true 2 6 := fun t => c465 h h16 h3 t _x42 h1 h12
  exact c15 h h17 h18
theorem c15684 (_x13 : p false 2 4) (_x4 : p false 0 4) (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c46 h h3 h0 t _x13 _x12 _x17
  have h5 : ¬ p false 1 3 := fun t => c34 h h3 h0 t _x12 _x13 _x19
  have h6 : ¬ p false 0 6 := fun t => c738 h t h3 _x19 _x13 _x12 _x18
  have h7 : ¬ p false 2 6 := fun t => c712 h h3 _x4 _x13 t _x18 _x17
  have h8 : ¬ p false 5 6 := fun t => c708 h h3 _x4 _x13 _x12 _x18 t
  exact c1364 h _x7 h5 h4 _x10 h6 h7 _x20 h8
theorem c15685 (_x42 : p true 5 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 2 3 := fun t => c323 h _x27 h1 t h4 h3 _x42
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c15683 h t _x42 _x27 _x17 _x18 _x10 _x7
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c435 h _x27 h1 h7 h3 t h11
  have h13 : ¬ p true 3 4 := fun t => c191 h _x27 h1 h7 h4 t h11
  have h14 : ¬ p true 0 4 := fun t => c437 h t h1 h7 h3 _x42 h11
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h18 : ¬ p false 1 6 := fun t => c538 h h6 h2 t _x18 h16 h15
  have h19 : ¬ p false 2 4 := fun t => c15684 h t h17 h15 h10 h9 _x17 _x18 _x10 _x7
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c443 h _x27 h1 h20 t h3 _x42
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 5 6 := fun t => c516 h h6 h2 h22 h16 _x18 t
  have h24 : ¬ p false 2 5 := fun t => c50 h h6 h2 h22 h16 h9 t
  have h25 : ¬ p false 0 6 := fun t => c518 h t h2 h22 h15 _x17 _x18
  exact c1574 h h0 _x7 h19 h24 h25 h18 h10 h23
theorem c15686 (_x4 : p false 0 4) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h4 : ¬ p false 1 4 := fun t => c522 h h2 h3 t _x20 _x18 _x17
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c15685 h t _x27 _x17 _x18 _x10 _x7
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 2 6 := fun t => c726 h h2 _x4 _x20 t _x12 _x17
  have h13 : ¬ p false 2 5 := fun t => c728 h h2 _x4 _x20 _x18 _x12 t
  have h14 : ¬ p false 1 3 := fun t => c508 h _x4 h3 t _x17 h7 _x20
  have h15 : ¬ p false 2 4 := fun t => c708 h h2 _x4 t _x12 _x18 h7
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1163 h h14 h4 _x10 t h8 h15 h13 h12)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h20 : ¬ p true 0 3 := fun t => c231 h _x27 t h0 h5 h19 h16
  have h21 : ¬ p true 3 6 := fun t => c331 h _x27 h9 h17 h10 h0 t
  have h22 : ¬ p false 4 5 := fun t => c540 h _x4 h3 h18 _x18 _x17 t
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h24 : ¬ p true 0 1 := fun t => c411 h _x27 t h10 h23 h19 h16
  exact c15087 h h10 h1 h20 h16 h21 h9 h23 h6 h24 h19 _x27 h11
theorem c15687 (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h4 : ¬ p false 1 4 := fun t => c522 h h2 h3 t _x20 _x18 _x17
  have h5 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h6 : ¬ p false 0 6 := fun t => c734 h t h2 _x17 _x12 _x13 _x20
  have h7 : ¬ p false 0 3 := fun t => c672 h h2 t _x12 _x13 _x20 _x21
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c878 h h5 h7 _x4 h6 _x7 h4 _x10 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c881 h h5 h7 _x4 h6 _x7 t h4 _x10)
  have h10 : ¬ p false 2 5 := fun t => c302 h h2 h3 h8 _x18 _x12 t
  have h11 : ¬ p false 2 6 := fun t => c298 h h2 h3 h8 t _x12 _x17
  exact c15022 h _x20 h10 h11 _x18 h5 h3 _x4 _x21 h2 h4 h9 _x7
theorem c15688 (_x35 : p true 2 5) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 3 5 := fun t => c5792 h h0 _x29 t _x23
  have h2 : ¬ p true 0 3 := fun t => c113 h _x25 t _x29 _x31 _x35 _x34
  have h3 : ¬ p true 4 6 := fun t => c451 h _x27 _x23 _x35 _x31 _x30 t
  have h4 : ¬ p true 3 4 := fun t => c99 h _x25 _x23 _x35 _x31 _x29 t
  have h5 : ¬ p true 1 6 := fun t => c479 h _x27 _x25 _x34 _x35 _x31 t
  exact c9277 h _x42 h2 h1 _x33 h4 _x25 _x30 h5 _x35 _x31 h3
theorem c15689 (_x33 : ¬ p true 2 3) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h4 : ¬ p false 1 4 := fun t => c522 h h2 h3 t _x20 _x18 _x17
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c15685 h t _x27 _x17 _x18 _x10 _x7
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p false 0 4 := fun t => c15686 h t h11 _x20 _x27 _x17 _x18 _x10 _x7
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p false 2 4 := fun t => c15687 h t h12 h11 _x20 h7 _x17 _x18 _x10 _x7
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 3 6 := fun t => c211 h _x27 h9 h15 h5 h0 t
  have h17 : ¬ p true 2 5 := fun t => c15688 h t h15 h13 _x33 h5 h6 _x27 h9 h10 h0
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c302 h h2 h3 t _x18 h11 h18
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : ¬ p true 4 5 := fun t => c447 h _x27 h9 h15 t h10 h20
  have h22 : ¬ p true 3 4 := fun t => c215 h _x27 h9 h15 t h0 h20
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c1693 h t _x33 h22 h16 h1 h17 h21 h6)
  have h26 : ¬ p false 2 6 := fun t => c15556 h h24 t h12 h8 _x27 _x20 h23 _x17 h11 _x10 _x7
  have h27 : ¬ p true 2 6 := fun t => c233 h h13 h25 h0 h20 t h15
  exact c15 h h26 h27
theorem c15690 (_x14 : ¬ p false 2 5) (_x15 : ¬ p false 2 6) (_x12 : ¬ p false 2 3) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x41 : ¬ p true 4 6) (_x9 : ¬ p false 1 4) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c1164 h _x8 _x9 _x10 t _x2 _x12 _x14 _x15)
  have h7 : ¬ p true 3 6 := fun t => c331 h _x27 h3 h5 h4 _x29 t
  have h8 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h4 h5 h0
  have h9 : ¬ p false 4 5 := fun t => c540 h _x4 _x1 h6 _x18 _x17 t
  have h10 : ¬ p false 3 4 := fun t => c546 h _x4 _x1 h6 h2 _x17 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h13 : ¬ p true 0 1 := fun t => c399 h _x27 t h1 h11 h5 h0
  have h14 : ¬ p true 1 6 := fun t => c455 h _x27 h3 h5 h11 h1 t
  exact c13110 h h14 _x41 _x42 h7 h4 h8 h13 h5 h12 _x29
theorem c15691 (_x13 : p false 2 4) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x20 : p false 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p false 1 3 := fun t => c508 h _x4 _x1 t _x17 h0 _x20
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c522 h h3 _x1 t _x20 _x18 _x17
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : ¬ p true 4 6 := fun t => c203 h _x27 h6 _x33 _x29 h5 t
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p false 2 6 := fun t => c712 h h3 _x4 _x13 t _x18 _x17
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c15690 h t h9 _x12 h1 _x4 h7 h4 _x42 _x27 _x2 _x17 _x18 _x1 _x10 _x29)
  have h12 : ¬ p false 1 6 := fun t => c426 h _x4 _x1 t h0 h11 _x13
  have h13 : ¬ p false 0 3 := fun t => c702 h h3 t _x18 _x20 _x13 h11
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 3 5 := fun t => c327 h _x27 h6 _x33 t h8 h14
  have h17 : ¬ p true 3 4 := fun t => c207 h _x27 h6 _x33 t h5 h14
  have h18 : ¬ p true 2 5 := fun t => c351 h _x27 h15 _x29 h8 t h10
  exact c14018 h h5 h7 _x42 h18 h2 _x33 h14 h16 h15 h10 _x27 h17
theorem c15692 (_x14 : ¬ p false 2 5) (_x13 : ¬ p false 2 4) (_x12 : ¬ p false 2 3) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x9 : ¬ p false 1 4) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x10 : ¬ p false 1 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : ¬ p true 3 6 := fun t => c211 h _x27 h0 h2 h1 _x29 t
  have h4 : ¬ p true 4 6 := fun t => c203 h _x27 h0 _x33 _x29 h1 t
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c1166 h _x8 _x9 _x10 t _x2 _x12 _x13 _x14)
  have h9 : ¬ p false 4 5 := fun t => c540 h _x4 _x1 h8 _x18 _x17 t
  have h10 : ¬ p false 3 4 := fun t => c546 h _x4 _x1 h8 h5 _x17 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h13 : ¬ p true 1 6 := fun t => c447 h _x27 h0 h2 h11 h6 t
  have h14 : ¬ p true 0 3 := fun t => c97 h t h0 h2 h11 h6 _x29
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c13110 h h13 h4 _x42 h3 h6 h14 t h7 h12 _x29)
  exact c69 h h0 h15 h6 h11 h12 _x33
theorem c15693 (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x13 : ¬ p false 2 4) (_x12 : ¬ p false 2 3) (_x8 : ¬ p false 1 3) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c1165 h _x8 _x9 _x10 _x11 _x2 _x12 _x13 t)
  have h4 : ¬ p true 0 3 := fun t => c239 h _x27 t _x33 h0 h1 h2
  have h5 : ¬ p false 0 3 := fun t => c692 h _x4 t _x17 _x14 h3 _x20
  exact c3 h h5 h4
theorem c15694 (_x4 : p false 0 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h4 : ¬ p false 1 4 := fun t => c522 h h2 h3 t _x20 _x18 _x17
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c15689 h t _x20 _x27 _x17 _x18 _x10 _x7)
  have h9 : ¬ p true 4 6 := fun t => c203 h _x27 h7 h8 h0 h5 t
  have h10 : ¬ p true 5 6 := fun t => c15685 h t _x27 _x17 _x18 _x10 _x7
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h13 : ¬ p false 1 3 := fun t => c508 h _x4 h3 t _x17 h11 _x20
  have h14 : ¬ p false 2 3 := fun t => c15686 h _x4 t _x20 _x27 _x17 _x18 _x10 _x7
  have h15 : ¬ p false 2 4 := fun t => c15691 h t h14 _x4 h8 _x20 h10 _x27 h6 _x17 _x18 h3 _x10 h0
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c211 h _x27 h7 h16 h5 h0 t
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c15692 h t h15 h14 h13 _x4 h8 h4 h10 _x27 h6 _x17 _x18 h3 _x10 h0)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c15693 h t h18 h15 h14 h13 _x4 h8 h4 _x20 _x27 h6 _x17 _x10)
  have h20 : ¬ p false 4 5 := fun t => c540 h _x4 h3 h19 _x18 _x17 t
  have h21 : ¬ p false 3 4 := fun t => c546 h _x4 h3 h19 h11 _x17 t
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h24 : ¬ p true 1 6 := fun t => c447 h _x27 h7 h16 h22 h12 t
  have h25 : ¬ p true 0 3 := fun t => c97 h t h7 h16 h22 h12 h0
  have h26 : ¬ p true 0 1 := fun t => c69 h h7 t h12 h22 h23 h8
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c1143 h h26 h25 t h1 h24 h17 h9 h10)
  exact c85 h h27 h7 h8 h0 h12 h22
theorem c15695 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c15689 h t _x20 _x27 _x17 _x18 _x10 _x7)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p false 0 4 := fun t => c15694 h t _x20 _x27 _x17 _x18 _x10 _x7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c85 h h9 h5 h6 h1 h7 t
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c510 h h3 h0 t _x18 _x20 h11
  have h13 : ¬ p false 1 4 := fun t => c522 h h3 h0 t _x20 _x18 _x17
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c253 h _x27 h9 h14 h1 h6 t
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p true 5 6 := fun t => c15685 h t _x27 _x17 _x18 _x10 _x7
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 0 3 := fun t => c15017 h _x20 h16 _x18 _x17 h18 h3 h13 _x13 t _x7
  have h20 : ¬ p false 1 6 := fun t => c418 h h3 h0 t h16 _x13 h11
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c878 h h4 h19 h8 t _x7 h13 _x10 h20)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p false 3 4 := fun t => c8955 h h21 h20 h13 _x17 _x7 t h8 h12 _x13 h16 _x18 h11
  have h24 : ¬ p true 3 4 := fun t => c207 h _x27 h5 h6 t h14 h22
  exact c16 h h23 h24
theorem c15696 (_x20 : p false 4 6) (_x27 : p true 0 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 1 4 := fun t => c522 h h6 h2 t _x20 _x18 _x17
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c15689 h t _x20 _x27 _x17 _x18 _x10 _x7)
  have h11 : ¬ p true 4 6 := fun t => c203 h _x27 h1 h10 h4 h9 t
  have h12 : ¬ p false 0 4 := fun t => c15694 h t _x20 _x27 _x17 _x18 _x10 _x7
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c85 h h13 h1 h10 h4 h3 t
  have h15 : ¬ p true 3 5 := fun t => c89 h h13 h1 h10 t h3 h9
  have h16 : ¬ p true 2 6 := fun t => c253 h _x27 h13 h9 h4 h10 t
  have h17 : ¬ p true 3 6 := fun t => c251 h _x27 h13 h9 h7 h10 t
  have h18 : ¬ p false 2 4 := fun t => c15695 h t _x20 _x27 _x17 _x18 _x10 _x7
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c257 h _x27 h13 h19 h10 h4 t
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c1892 h h5 t h15 h14 h20 h16 h17 h11)
  have h23 : ¬ p false 3 4 := fun t => c542 h h6 h2 h21 _x20 t _x17
  have h24 : ¬ p true 3 4 := fun t => c99 h h13 h1 h22 h3 h4 t
  exact c16 h h23 h24
theorem c15697 (_x34 : p true 2 4) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x23 : p true 0 2) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 2 3 := fun t => c203 h _x27 _x23 t h0 _x30 _x41
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c191 h _x27 _x23 h2 h0 t _x41
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h5 : ¬ p true 3 6 := fun t => c211 h _x27 _x23 _x34 _x30 h0 t
  have h6 : ¬ p true 0 3 := fun t => c227 h _x27 t h0 h2 _x34 _x41
  exact c1693 h h6 h1 h3 h5 h4 _x35 _x40 _x42
theorem c15698 (_x27 : p true 0 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 5 6 := fun t => c15685 h t _x27 _x17 _x18 _x10 _x7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c15696 h t _x27 _x17 _x18 _x10 _x7
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c435 h _x27 h1 h7 h3 t h11
  have h13 : ¬ p true 3 4 := fun t => c191 h _x27 h1 h7 h4 t h11
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : ¬ p false 1 6 := fun t => c538 h h6 h2 t _x18 h15 h14
  have h17 : ¬ p false 1 4 := fun t => c516 h h6 h2 t h15 _x18 h9
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c203 h _x27 h1 t h4 h18 h11
  have h20 : ¬ p true 2 5 := fun t => c451 h _x27 h1 t h3 h18 h11
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h23 : ¬ p true 2 4 := fun t => c15697 h t h20 h18 h12 h11 h8 _x27 h1 _x7
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h25 : ¬ p false 0 4 := fun t => c708 h h6 t h24 h21 _x18 h9
  have h26 : ¬ p false 0 6 := fun t => c738 h t h6 h14 h24 h21 _x18
  have h27 : ¬ p false 1 3 := fun t => c34 h h6 h2 t h21 h24 h14
  have h28 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  have h29 : ¬ p false 2 6 := fun t => c8138 h h26 h24 h0 h27 _x10 h14 h22 _x7 _x17 h16 t _x18
  have h30 : ¬ p true 3 6 := fun t => c193 h h28 h1 h7 h4 t h11
  have h31 : p true 2 6 := Classical.byContradiction (fun t => c15 h h29 t)
  have h32 : p true 0 3 := Classical.byContradiction (fun t => c1693 h t h19 h13 h30 h5 h20 h12 h8)
  exact c225 h h32 h1 h31 h11 h18 h4
theorem c15699 (_x12 : p false 2 3) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x23 : p true 0 2) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c302 h h1 _x1 t _x18 _x12 _x14
  have h3 : ¬ p false 3 4 := fun t => c730 h _x6 h1 _x14 _x12 t _x20
  have h4 : ¬ p false 0 4 := fun t => c728 h h1 t _x20 _x18 _x12 _x14
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  exact c219 h h7 _x23 _x36 h5 _x29 h6
theorem c15700 (_x20 : p false 4 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 6 := fun t => c15698 h t _x17 _x18 _x10 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h4 h3)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h4 h3)
  have h7 : ¬ p true 0 3 := fun t => c97 h t h2 h5 h6 h0 h3
  have h8 : ¬ p false 2 4 := fun t => c11192 h t h4 h3
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h4 h3)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h4)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p false 1 4 := fun t => c11997 h t _x20 h11 h13 h4 h3
  have h15 : ¬ p false 2 6 := fun t => c12028 h t _x20 _x7 h4 h3
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h18 : ¬ p true 3 6 := fun t => c819 h h0 h3 t h17 h5 h6
  have h19 : ¬ p false 2 3 := fun t => c15699 h t h17 _x20 h9 h10 h2 _x18 h11 h3
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c799 h h0 h3 h20 h17 t h6
  have h22 : ¬ p true 0 4 := fun t => c85 h t h2 h20 h3 h0 h6
  have h23 : ¬ p true 5 6 := fun t => c801 h h16 h3 h20 h17 t h6
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h26 : ¬ p false 1 3 := fun t => c508 h h24 h11 t _x17 h25 _x20
  have h27 : p false 1 6 := Classical.byContradiction (fun t => c1165 h h26 h14 _x10 t h1 h19 h8 h15)
  have h28 : ¬ p false 3 4 := fun t => c546 h h24 h11 h27 h25 _x17 t
  have h29 : p true 3 4 := Classical.byContradiction (fun t => c16 h h28 t)
  have h30 : ¬ p true 1 6 := fun t => c861 h t h0 h6 h29 h20 h17
  have h31 : ¬ p true 0 1 := fun t => c69 h h2 t h0 h6 h29 h20
  exact c1143 h h31 h7 h22 h12 h30 h18 h21 h23
theorem c15701 (_x4 : p false 0 4) (_x33 : ¬ p true 2 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p true 0 6 := fun t => c15698 h t _x17 _x18 _x10 _x7
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h3 h0)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 1 6 := fun t => c302 h h2 h5 t _x18 h6 h4
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c5792 h h6 h0 t h10
  have h12 : ¬ p false 4 6 := fun t => c15700 h t _x17 _x18 _x10 _x7
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h3 h0)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h3 h0)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h3 h0)
  have h17 : ¬ p false 2 4 := fun t => c11192 h t h3 h0
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h21 : ¬ p false 4 5 := fun t => c722 h h18 _x4 t h4 h6 _x18
  have h22 : ¬ p false 5 6 := fun t => c13331 h h4 h6 t _x4 h15 h18 h5 _x18
  have h23 : ¬ p false 2 6 := fun t => c11857 h t _x10 h7 h5 h12 h4 _x4 h21 _x7 _x17 h17 h18
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h23 t)
  have h26 : ¬ p true 3 6 := fun t => c761 h h0 h20 h14 h16 h24 t
  have h27 : ¬ p true 3 4 := fun t => c789 h h0 h20 h25 h24 h16 t
  have h28 : ¬ p true 0 4 := fun t => c441 h t h10 h20 h8 h24 h16
  have h29 : ¬ p true 0 1 := fun t => c417 h h10 t h19 h24 h13 h14
  exact c992 h h29 h28 h1 h3 _x33 h27 h11 h26
theorem c15702 (_x33 : ¬ p true 2 3) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15700 h t _x17 _x18 _x10 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 6 := fun t => c15698 h t _x17 _x18 _x10 _x7
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h3 h2)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h3 h2)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t h3 h2
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h3 h2)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h9 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h17 : ¬ p false 1 6 := fun t => c302 h h14 h11 t _x18 h16 h7
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p false 0 4 := fun t => c15701 h t _x33 _x17 _x18 _x10 _x7
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c437 h h20 h10 h15 h12 t h1
  have h22 : ¬ p true 2 6 := fun t => c461 h h20 h10 t h18 h12 h5
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h25 : ¬ p false 1 3 := fun t => c5050 h _x17 h17 h8 h4 h16 h7 t h23 h22
  have h26 : ¬ p false 3 4 := fun t => c7031 h h4 h6 h7 _x10 t h0 h24 h11 _x7 _x17 h8
  exact c1265 h _x7 h25 _x10 h17 h19 h6 h26 h0
theorem c15703 (_x17 : p false 3 5) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c15681 h t _x17 _x18 _x10 _x7
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 0 6 := fun t => c15698 h t _x17 _x18 _x10 _x7
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h7 h2)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t h7 h2
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h7 h2)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h7 h2)
  have h13 : ¬ p false 4 6 := fun t => c15700 h t _x17 _x18 _x10 _x7
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c15702 h t _x17 _x18 _x10 _x7)
  have h16 : ¬ p true 2 6 := fun t => c799 h h1 h2 h15 t h14 h11
  have h17 : ¬ p true 0 4 := fun t => c85 h t h6 h15 h2 h1 h11
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : ¬ p false 1 3 := fun t => c282 h h4 h0 t _x18 h18 h9
  have h21 : ¬ p false 3 4 := fun t => c718 h h8 h19 t _x17 h9 h18
  have h22 : ¬ p false 1 6 := fun t => c300 h h12 h0 t h18 h9 _x17
  have h23 : ¬ p false 4 5 := fun t => c700 h h19 h12 _x18 h18 h9 t
  exact c1262 h _x7 h20 _x10 h22 h10 h21 h23 h13
theorem c15704 (_x12 : p false 2 3) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x18 : p false 3 6) (_x1 : p false 0 1) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c5792 h _x12 _x29 _x38 t
  have h1 : ¬ p false 0 2 := fun t => c176 h t _x1 _x9 _x20 _x18 _x12
  exact c2 h h1 h0
theorem c15705 (_x2 : p false 0 2) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h2 : ¬ p false 3 5 := fun t => c15703 h t _x18 _x10 _x7
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h4 h0 t h2)
  have h6 : ¬ p false 2 3 := fun t => c15704 h t _x20 h5 h3 _x18 h1 h0
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h2 t h0)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c4881 h _x4 t h1 _x2
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c355 h h8 h13 h7 h4 h9 t
  have h15 : ¬ p true 2 6 := fun t => c363 h h8 h13 h3 h9 h4 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : ¬ p false 2 5 := fun t => c404 h _x2 h1 h5 _x20 h16 t
  have h19 : ¬ p false 3 4 := fun t => c516 h h11 h1 h5 t _x18 h16
  have h20 : ¬ p false 2 4 := fun t => c396 h h11 h1 h5 t h17 h16
  have h21 : ¬ p false 4 5 := fun t => c400 h _x2 h1 h5 t h16 h17
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h24 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h26 : ¬ p true 1 6 := fun t => c359 h h8 h13 h7 h22 h9 t
  have h27 : p true 4 6 := Classical.byContradiction (fun t => c3645 h h9 h25 h4 h22 h23 h7 h24 t h26 h0 h14 h15)
  exact c227 h h8 h13 h0 h4 h24 h27
theorem c15706 (_x13 : p false 2 4) (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c11418 h _x17 t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 5 6 := fun t => c311 h h2 h4 h3 h1 h0 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h3 h1 t _x17)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h1)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c394 h h8 _x1 h7 _x13 t h6
  have h12 : ¬ p false 2 6 := fun t => c396 h h10 _x1 h7 _x13 t h6
  exact c10302 h _x2 h12 _x1 h5 h7 h6 _x39 _x7 _x12 h11 h8 h1
theorem c15707 (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h2 : ¬ p false 3 5 := fun t => c15703 h t _x18 _x10 _x7
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h4 h0 t h2)
  have h6 : ¬ p false 2 3 := fun t => c15704 h t _x20 h5 h3 _x18 h1 h0
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h2 t h0)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h2 t h0)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h14 : ¬ p true 3 6 := fun t => c315 h h9 h13 h4 h10 h3 t
  have h15 : ¬ p true 5 6 := fun t => c311 h h9 h13 h4 h0 h3 t
  have h16 : ¬ p true 1 6 := fun t => c327 h h9 h13 h7 h3 h10 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 3 4 := fun t => c516 h h12 h1 h5 t _x18 h17
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 0 4 := fun t => c79 h t h13 h4 h10 h3 h19
  have h21 : ¬ p true 4 6 := fun t => c191 h h9 h13 h4 h0 h19 t
  have h22 : ¬ p false 2 4 := fun t => c15706 h t h14 _x2 h6 h2 h1 _x7
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13 h h22 t)
  have h24 : ¬ p true 0 1 := fun t => c65 h h13 t h10 h3 h19 h23
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c1143 h h24 t h20 h11 h16 h14 h21 h15)
  have h26 : ¬ p true 2 6 := fun t => c363 h h9 h25 h3 h10 h4 t
  have h27 : ¬ p true 4 5 := fun t => c81 h h25 h13 h4 h10 t h19
  have h28 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h26)
  have h29 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h27)
  have h30 : ¬ p false 2 5 := fun t => c402 h h12 h1 h5 _x20 h28 t
  exact c11232 h _x18 _x2 h17 h30 h29 h1 _x7 h5 h2 h22 h8 h12
theorem c15708 (_x42 : p true 5 6) (_x13 : p false 2 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c15707 h t _x20 _x18 _x10 _x7)
  have h1 : ¬ p false 0 4 := fun t => c15705 h h0 t _x20 _x18 _x10 _x7
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h5 : ¬ p false 3 5 := fun t => c15703 h t _x18 _x10 _x7
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h7 h3 t h5)
  have h9 : ¬ p false 2 3 := fun t => c15704 h t _x20 h8 h6 _x18 h4 h3
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h5 t h3)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p true 2 4 := fun t => c15662 h _x42 h10 t h11 h0 h4 h12 h7
  have h16 : ¬ p true 0 2 := fun t => c323 h h11 t h10 h3 h12 _x42
  have h17 : ¬ p true 0 3 := fun t => c355 h h11 t h10 h7 h12 _x42
  have h18 : ¬ p true 0 1 := fun t => c263 h h11 t h7 h10 h6 _x42
  have h19 : ¬ p true 3 4 := fun t => c595 h h11 h2 t h3 h12 _x42
  have h20 : ¬ p true 1 4 := fun t => c587 h h11 h2 t h3 h6 _x42
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1061 h h18 h16 h17 h13 h20 h15 h19 t)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c6382 h h18 h22 h21 t h10 h16 h6 h11 h3)
  exact c702 h h14 h22 _x18 _x20 _x13 h23
theorem c15709 (_x13 : p false 2 4) (_x20 : p false 4 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c15707 h t _x20 _x18 _x10 _x7)
  have h1 : ¬ p false 0 4 := fun t => c15705 h h0 t _x20 _x18 _x10 _x7
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 5 := fun t => c15703 h t _x18 _x10 _x7
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h4 h3 t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h5 t h3)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p true 5 6 := fun t => c15708 h t _x13 _x20 _x18 _x10 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c404 h h0 h9 h6 _x20 h13 t
  have h15 : ¬ p false 3 4 := fun t => c516 h h11 h9 h6 t _x18 h13
  have h16 : ¬ p false 2 6 := fun t => c396 h h11 h9 h6 _x13 t h13
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  exact c719 h h7 h2 h18 h8 h17 h19
theorem c15710 (_x20 : p false 4 6) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 5 := fun t => c15703 h t _x18 _x10 _x7
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 h0 t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h2 t h0)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c15704 h t _x20 h3 h5 _x18 h6 h0
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c15707 h t _x20 _x18 _x10 _x7)
  have h13 : ¬ p false 0 4 := fun t => c15705 h h12 t _x20 _x18 _x10 _x7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p false 2 4 := fun t => c15709 h t _x20 _x18 _x10 _x7
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c257 h h4 h14 h16 h11 h0 t
  have h18 : ¬ p true 5 6 := fun t => c15662 h t h11 h16 h4 h12 h6 h7 h1
  have h19 : ¬ p true 0 3 := fun t => c127 h h14 t h5 h7 h1 h16
  have h20 : ¬ p true 3 6 := fun t => c255 h h4 h14 h16 h1 h0 t
  have h21 : ¬ p true 0 1 := fun t => c63 h h14 t h7 h5 h11 h16
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h25 : ¬ p false 3 4 := fun t => c564 h h9 h24 t h3 h22 h23
  have h26 : ¬ p false 2 5 := fun t => c404 h h12 h6 h3 _x20 h23 t
  have h27 : ¬ p false 4 5 := fun t => c520 h h24 h6 h3 t h23 _x18
  have h28 : p true 3 4 := Classical.byContradiction (fun t => c16 h h25 t)
  have h29 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  have h30 : p true 4 5 := Classical.byContradiction (fun t => c19 h h27 t)
  have h31 : ¬ p true 0 2 := fun t => c79 h h14 t h1 h7 h5 h28
  have h32 : ¬ p true 2 6 := fun t => c259 h h4 h14 h28 h0 h1 t
  exact c13164 h h18 h17 h7 h21 h0 h31 h29 h16 h20 h32 h30
theorem c15711 (_x12 : p false 2 3) (_x2 : p false 0 2) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15710 h t _x18 _x10 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 3 5 := fun t => c15703 h t _x18 _x10 _x7
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h3 h2 t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h4 t h2)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h4 t h2)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p true 0 2 := fun t => c5792 h _x12 h2 h8 t
  have h14 : ¬ p false 2 4 := fun t => c166 h h6 h9 h5 t _x12 _x18
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c15667 h h15 t h1 h7 _x2 _x10 _x7
  have h17 : ¬ p true 0 3 := fun t => c227 h h7 t h2 h3 h15 h1
  have h18 : ¬ p true 3 6 := fun t => c763 h h10 h3 h15 h1 t h8
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h21 : ¬ p false 3 4 := fun t => c516 h h12 h9 h5 t _x18 h19
  have h22 : ¬ p false 0 4 := fun t => c4881 h t h20 h9 _x2
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h25 : ¬ p true 1 6 := fun t => c599 h h7 h24 h23 h8 h10 t
  have h26 : ¬ p true 2 6 := fun t => c259 h h7 h24 h23 h2 h3 t
  have h27 : ¬ p true 0 1 := fun t => c527 h h7 t h10 h8 h23 h1
  exact c1155 h h27 h13 h17 h11 h25 h26 h18 h16
theorem c15712 (_x42 : p true 5 6) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15711 h t _x2 _x18 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c15710 h t _x18 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p false 3 5 := fun t => c15703 h t _x18 _x10 _x7
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h5 t h4)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 2 4 := fun t => c15662 h _x42 h1 t h6 _x2 h8 h9 h11
  have h13 : ¬ p true 0 2 := fun t => c323 h h6 t h1 h4 h9 _x42
  have h14 : ¬ p true 0 3 := fun t => c355 h h6 t h1 h11 h9 _x42
  have h15 : ¬ p true 0 1 := fun t => c263 h h6 t h11 h1 h7 _x42
  have h16 : ¬ p true 3 4 := fun t => c745 h h9 h11 h1 t h3 _x42
  have h17 : ¬ p true 1 4 := fun t => c749 h t h11 h1 h7 _x42 h3
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h19 : ¬ p true 4 5 := fun t => c6382 h h15 h18 t _x14 h1 h13 h7 h6 h4
  exact c1061 h h15 h13 h14 h10 h17 h12 h16 h19
theorem c15713 (_x13 : p false 2 4) (_x2 : p false 0 2) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15711 h t _x2 _x18 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 4 6 := fun t => c15710 h t _x18 _x10 _x7
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 5 := fun t => c15703 h t _x18 _x10 _x7
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h5 h4 t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h6 t h4)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 2 5 := fun t => c10618 h h5 h3 h10 h0 h7 _x18 h9 t _x13 h8 h13
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c15712 h t h14 _x2 _x18 _x10 _x7
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c516 h h13 h10 h7 t _x18 h17
  have h19 : ¬ p false 1 6 := fun t => c444 h h13 _x2 _x13 h7 t h17
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  exact c851 h h21 h11 h15 h1 h20 h3
theorem c15714 (_x2 : p false 0 2) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15710 h t _x18 _x10 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 3 5 := fun t => c15703 h t _x18 _x10 _x7
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h3 h2 t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h4 t h2)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c15711 h t _x2 _x18 _x10 _x7
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p false 2 4 := fun t => c15713 h t _x2 _x18 _x10 _x7
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c15662 h t h13 h15 h6 _x2 h8 h9 h3
  have h17 : ¬ p true 0 3 := fun t => c227 h h6 t h2 h3 h15 h1
  have h18 : ¬ p true 3 6 := fun t => c763 h h9 h3 h15 h1 t h7
  have h19 : ¬ p true 0 1 := fun t => c155 h h6 t h2 h13 h15 h1
  have h20 : ¬ p true 1 6 := fun t => c855 h t h9 h7 h13 h15 h1
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h23 : ¬ p false 3 4 := fun t => c516 h h11 h8 h5 t _x18 h21
  have h24 : ¬ p false 0 4 := fun t => c4881 h t h22 h8 _x2
  have h25 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h27 : ¬ p true 0 2 := fun t => c79 h h26 t h3 h9 h7 h25
  have h28 : ¬ p true 2 6 := fun t => c259 h h6 h26 h25 h2 h3 t
  exact c1155 h h19 h27 h17 h10 h20 h28 h18 h16
theorem c15715 (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 3 5 := fun t => c15703 h t _x18 _x10 _x7
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c11418 h h5 t h1)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h4 h1 t h5)
  have h9 : ¬ p false 4 6 := fun t => c15710 h t _x18 _x10 _x7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : ¬ p false 0 2 := fun t => c15714 h t _x18 _x10 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c311 h h7 h12 h4 h1 h6 t
  have h14 : ¬ p true 3 4 := fun t => c191 h h7 h12 h4 h1 t h10
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  exact c516 h h3 h0 h8 h16 _x18 h15
theorem c15716 (_x37 : ¬ p true 3 4) (_x17 : ¬ p false 3 5) (_x23 : ¬ p true 0 2) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h0)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : ¬ p false 1 6 := fun t => c188 h _x2 h5 t _x20 h10 _x12
  have h12 : ¬ p false 2 5 := fun t => c730 h h1 h8 t _x12 h10 _x20
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : ¬ p true 0 3 := fun t => c365 h _x27 t h2 h14 h9 h13
  have h16 : ¬ p true 0 1 := fun t => c267 h _x27 t h9 h14 h2 h4
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h18 : ¬ p false 0 4 := fun t => c4881 h t h17 h5 _x2
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c475 h _x27 h19 t h9 h6 _x42
  have h21 : ¬ p true 1 4 := fun t => c587 h _x27 h19 t h0 h2 _x42
  have h22 : ¬ p true 4 5 := fun t => c603 h _x27 h19 t h6 h0 h4
  exact c3542 h h7 _x23 h16 h22 h21 _x37 h13 h2 h20 h14 h9
theorem c15717 (_x9 : p false 1 4) (_x23 : ¬ p true 0 2) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 5 := fun t => c46 h h4 h0 _x9 _x13 _x12 t
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c15716 h t h6 _x23 _x20 _x12 _x42 _x27 _x2 _x10 _x7)
  have h9 : ¬ p true 0 4 := fun t => c595 h _x27 t h8 h2 h1 _x42
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c4881 h h10 t h0 _x2
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c347 h _x27 h12 h2 h5 t _x42
  have h14 : ¬ p true 2 6 := fun t => c363 h _x27 h12 h7 h1 h5 t
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  exact c402 h h4 h0 _x9 _x20 h16 h15
theorem c15718 (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 h0 _x9 t)
  have h5 : ¬ p false 0 6 := fun t => c734 h t h2 h4 _x12 _x13 _x20
  have h6 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h8 : ¬ p false 5 6 := fun t => c624 h h2 _x2 _x12 _x16 _x20 t
  have h9 : ¬ p false 2 6 := fun t => c662 h h2 _x2 t _x20 _x16 h4
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c1365 h _x7 t _x9 _x10 h5 h9 h6 h8)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c2437 h _x2 h7 _x20 h10 _x13 _x12 t h9)
  exact c38 h h2 h7 h10 _x16 _x13 h11
theorem c15719 (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p false 3 4 := fun t => c15718 h t _x9 _x20 _x13 _x12 _x2 _x10 _x7
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c595 h _x27 t h5 h2 h1 _x42
  have h7 : ¬ p true 0 3 := fun t => c563 h _x27 t h5 h3 h1 _x42
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  exact c4881 h h8 h9 h0 _x2
theorem c15720 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c15719 h t _x20 _x13 _x12 _x42 _x27 _x2 _x10 _x7)
  have h5 : ¬ p false 3 5 := fun t => c46 h h3 h0 h4 _x13 _x12 t
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c15717 h h4 t _x20 _x13 _x12 _x42 _x27 _x2 _x10 _x7)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  exact c5792 h _x12 h1 h7 h6
theorem c15721 (_x16 : p false 3 4) (_x6 : p false 0 6) (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 2 5 := fun t => c50 h h4 h1 _x9 _x16 _x12 t
  have h7 : ¬ p false 2 6 := fun t => c170 h _x6 h1 _x9 _x16 _x12 t
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : ¬ p false 0 3 := fun t => c5002 h h0 _x20 h6 h7 t _x2 h1
  have h10 : ¬ p true 0 3 := fun t => c347 h _x27 t h2 h5 h8 _x42
  exact c3 h h9 h10
theorem c15722 (_x9 : p false 1 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15720 h t _x13 _x12 _x42 _x27 _x2 _x10 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 3 5 := fun t => c46 h h8 h4 _x9 _x13 _x12 t
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h10 t h6)
  have h13 : ¬ p false 3 4 := fun t => c15721 h t h12 _x9 h0 _x12 _x42 _x27 _x2 _x10 _x7
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c2332 h h14 h11 _x42 h1 t h3
  have h16 : ¬ p true 2 5 := fun t => c777 h h6 h9 t _x42 h1 h14
  have h17 : ¬ p true 2 6 := fun t => c783 h h5 h9 t h1 h14 h11
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  exact c398 h h12 h4 _x9 h18 h19 h20
theorem c15723 (_x35 : p true 2 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 0 3 := fun t => c347 h _x27 t h0 h1 _x35 _x42
  have h3 : ¬ p true 0 4 := fun t => c467 h _x27 t _x30 h1 _x35 _x42
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  exact c4881 h h5 h4 _x1 _x2
theorem c15724 (_x4 : p false 0 4) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x34 : ¬ p true 2 4) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c38 h h3 h0 t _x16 _x13 _x14
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h5 h1 _x9 t)
  have h7 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c4340 h h7 _x10 h4 _x9 _x7 _x16 _x20 h6 t _x4 _x2)
  have h9 : ¬ p true 2 6 := fun t => c10874 h _x4 t h5 h0 _x12 h6 _x14 _x13 h8 h1
  exact c10873 h h9 h5 h0 _x12 h6 _x14 _x34 h8 h1
theorem c15725 (_x16 : p false 3 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : ¬ p false 1 4 := fun t => c15722 h t _x13 _x12 _x42 _x27 _x2 _x10 _x7
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : ¬ p true 2 5 := fun t => c15723 h t h2 _x42 _x27 _x2 h0 _x7
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h6 h5 h1 t)
  have h8 : ¬ p false 4 6 := fun t => c15720 h t _x13 _x12 _x42 _x27 _x2 _x10 _x7
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c15667 h t _x42 h9 _x27 _x2 _x10 _x7
  have h11 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c38 h h15 h0 t _x16 _x13 h4
  have h17 : ¬ p false 0 4 := fun t => c15724 h t _x16 h4 h1 h10 h8 _x13 _x12 _x2 _x10 _x7
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 4 5 := fun t => c603 h _x27 h18 t h13 h5 h12
  have h20 : ¬ p true 0 3 := fun t => c585 h h18 t h12 _x42 h13 h2
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : ¬ p false 0 6 := fun t => c10875 h _x16 _x7 h22 h1 h0 h8 h7 h4 _x13 t h15
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c1366 h _x7 h16 h1 _x10 h23 t h11 h8)
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c1363 h _x7 h16 h1 _x10 h23 h11 h8 t)
  exact c668 h h22 _x2 h24 h25 h21 _x16
theorem c15726 (_x13 : p false 2 4) (_x12 : p false 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p false 1 4 := fun t => c15722 h t _x13 _x12 _x42 _x27 _x2 _x10 _x7
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c15725 h t _x13 _x12 _x42 _x27 _x2 _x10 _x7
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c595 h _x27 t h6 h2 h1 _x42
  have h8 : ¬ p true 0 3 := fun t => c563 h _x27 t h6 h4 h1 _x42
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  exact c4881 h h9 h10 h0 _x2
theorem c15727 (_x12 : p false 2 3) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 2 4 := fun t => c15726 h t _x12 _x42 _x27 _x2 _x10 _x7
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p true 4 6 := fun t => c15667 h h7 _x42 t _x27 _x2 _x10 _x7
  have h9 : ¬ p true 0 4 := fun t => c255 h _x27 t h7 h5 h4 h1
  have h10 : ¬ p true 3 4 := fun t => c757 h h3 h5 h7 t h1 _x42
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h14 : ¬ p false 2 6 := fun t => c13325 h t h11 h6 h12 _x12 h2 _x7
  have h15 : ¬ p false 0 3 := fun t => c4881 h h12 t h2 _x2
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : ¬ p true 2 5 := fun t => c347 h _x27 h17 h4 h5 t _x42
  have h19 : ¬ p true 0 2 := fun t => c345 h h17 t h16 _x42 h3 h4
  have h20 : ¬ p true 1 4 := fun t => c231 h _x27 h17 h4 t h7 h16
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c15716 h h10 t h19 h11 _x12 _x42 _x27 _x2 _x10 _x7)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  exact c52 h _x2 h2 h23 h13 h22 h21
theorem c15728 (_x42 : p true 5 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 2 3 := fun t => c15727 h t _x42 _x27 _x2 _x10 _x7
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c15662 h _x42 h8 t _x27 _x2 h2 h3 h6
  have h10 : ¬ p true 0 2 := fun t => c323 h _x27 t h8 h4 h3 _x42
  have h11 : ¬ p true 0 3 := fun t => c355 h _x27 t h8 h6 h3 _x42
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c4881 h t h12 h2 _x2
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c595 h _x27 h14 t h4 h3 _x42
  have h16 : ¬ p true 1 4 := fun t => c251 h _x27 h14 t h6 h8 h1
  have h17 : ¬ p true 4 5 := fun t => c603 h _x27 h14 t h3 h4 h1
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1061 h t h10 h11 h5 h16 h9 h15 h17)
  have h21 : ¬ p true 3 5 := fun t => c263 h _x27 h20 h6 h8 t _x42
  have h22 : ¬ p true 2 5 := fun t => c275 h _x27 h20 h4 h8 t _x42
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h21)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  exact c52 h _x2 h2 h19 h18 h23 h24
theorem c15729 (_x13 : p false 2 4) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 3 5 := fun t => c46 h h6 h2 _x9 _x13 _x12 t
  have h9 : ¬ p false 2 6 := fun t => c396 h h6 h2 _x9 _x13 t h1
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h8 t h4)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h13 : ¬ p true 0 3 := fun t => c363 h _x27 t h10 h3 h7 h12
  have h14 : ¬ p false 2 5 := fun t => c394 h h11 h2 _x9 _x13 t h1
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 4 6 := fun t => c672 h h6 h15 _x12 _x13 t h1
  exact c4960 h h10 h16 h14 h9 h15 _x2 h2
theorem c15730 (_x9 : p false 1 4) (_x12 : p false 2 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 2 4 := fun t => c15729 h t _x9 _x12 _x27 _x2 _x10 _x7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c255 h _x27 t h10 h8 h5 h3
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c4881 h h12 t h4 _x2
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c227 h _x27 h14 h5 h8 h10 t
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c624 h h7 _x2 _x12 t h16 h1
  have h18 : ¬ p false 2 5 := fun t => c404 h _x2 h4 _x9 h16 h1 t
  have h19 : ¬ p false 2 6 := fun t => c13325 h t h16 h9 h12 _x12 h4 _x7
  have h20 : ¬ p false 3 5 := fun t => c628 h h12 _x2 _x12 t h1 h16
  exact c1413 h _x7 h9 h18 h19 h13 h17 h20 h2
theorem c15731 (_x20 : p false 4 6) (_x12 : p false 2 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 1 4 := fun t => c15730 h t _x12 _x27 _x2 _x10 _x7
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h4 h3 h5 t)
  have h7 : ¬ p false 1 6 := fun t => c308 h _x2 h2 t h1 h6 _x12
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c624 h h13 _x2 _x12 t _x20 h1
  have h15 : ¬ p false 0 4 := fun t => c628 h t _x2 _x12 h6 h1 _x20
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  exact c15527 h h8 h16 h17 h10 _x27 h11 _x7
theorem c15732 (_x4 : p false 0 4) (_x16 : p false 3 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 1 4 := fun t => c15730 h t _x12 _x27 _x2 _x10 _x7
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 h2 h4 t)
  have h6 : ¬ p false 0 6 := fun t => c634 h t _x2 _x13 _x16 h5 h1
  have h7 : ¬ p false 4 6 := fun t => c15731 h t _x12 _x27 _x2 _x10 _x7
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c4881 h _x4 t h10 _x2
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c4340 h h9 _x10 t h4 _x7 _x16 h7 h5 h6 _x4 _x2)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : ¬ p false 4 5 := fun t => c34 h h13 h10 h15 _x12 _x13 t
  have h18 : ¬ p true 4 5 := fun t => c555 h _x27 h16 h2 h11 t h8
  exact c19 h h17 h18
theorem c15733 (_x16 : p false 3 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15731 h t _x12 _x27 _x2 _x10 _x7
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 1 4 := fun t => c15730 h t _x12 _x27 _x2 _x10 _x7
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 h1 h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c634 h t _x2 _x13 _x16 h4 h7
  have h15 : ¬ p false 0 4 := fun t => c15732 h t _x16 _x13 _x12 _x27 _x2 _x10 _x7
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 2 4 := fun t => c255 h _x27 h16 t h2 h1 h9
  have h18 : ¬ p true 4 5 := fun t => c603 h _x27 h16 t h11 h1 h9
  have h19 : ¬ p true 0 3 := fun t => c13512 h h5 h6 h17 h18 h16 h9 h13 t _x2 h11 _x27 _x16 h2
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : ¬ p false 1 3 := fun t => c34 h h13 h10 t _x12 _x13 h20
  have h23 : ¬ p false 2 6 := fun t => c684 h h13 h21 _x16 _x13 t h7
  exact c1366 h _x7 h22 h3 _x10 h14 h23 h8 h0
theorem c15734 (_x37 : p true 3 4) (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p false 4 6 := fun t => c15731 h t h0 _x27 _x2 _x10 _x7
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 1 4 := fun t => c15730 h t h0 _x27 _x2 _x10 _x7
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h7 h6 h8 t)
  have h10 : ¬ p false 1 6 := fun t => c308 h _x2 h5 t h4 h9 h0
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h13 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h17 : ¬ p true 0 4 := fun t => c15527 h h11 _x37 t h14 _x27 h15 _x7
  have h18 : ¬ p true 0 2 := fun t => c195 h _x27 t h7 h12 _x37 h14
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h20 : ¬ p false 0 3 := fun t => c4881 h h19 t h5 _x2
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p true 4 5 := fun t => c567 h _x27 h21 _x37 t h15 h11
  have h23 : ¬ p true 2 4 := fun t => c227 h _x27 h21 h6 h7 t h2
  have h24 : ¬ p true 3 5 := fun t => c571 h _x27 h21 t h15 h12 h2
  have h25 : ¬ p true 2 6 := fun t => c243 h _x27 h21 _x37 h12 h7 t
  exact c1543 h h18 _x33 h23 h25 h16 h24 h22 h3
theorem c15735 (_x33 : ¬ p true 2 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 4 6 := fun t => c15731 h t h5 _x27 _x2 _x10 _x7
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c15734 h t _x33 _x27 _x2 _x10 _x7
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c15733 h h9 t h5 _x27 _x2 _x10 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c255 h _x27 t h11 h4 h3 h1
  have h13 : ¬ p true 0 3 := fun t => c227 h _x27 t h3 h4 h11 h7
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  exact c4881 h h14 h15 h2 _x2
theorem c15736 (_x12 : p false 2 3) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c15735 h t _x27 _x2 _x10 _x7)
  have h1 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 1 4 := fun t => c15730 h t _x12 _x27 _x2 _x10 _x7
  have h6 : ¬ p false 4 6 := fun t => c15731 h t _x12 _x27 _x2 _x10 _x7
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : ¬ p true 0 4 := fun t => c251 h _x27 t h7 h4 h0 h2
  have h10 : ¬ p true 0 3 := fun t => c235 h _x27 t h0 h4 h7 h8
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  exact c4881 h h11 h12 h3 _x2
theorem c15737 (_x9 : p false 1 4) (_x20 : p false 4 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c15735 h t _x27 _x2 _x10 _x7)
  have h1 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 1 6 := fun t => c444 h h9 _x2 _x13 _x9 t h2
  have h12 : ¬ p false 2 6 := fun t => c396 h h9 h5 _x9 _x13 t h2
  have h13 : ¬ p false 2 5 := fun t => c404 h _x2 h5 _x9 _x20 h2 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h17 : ¬ p true 0 1 := fun t => c287 h _x27 t h6 h16 h0 h4
  have h18 : ¬ p true 0 2 := fun t => c331 h _x27 t h16 h6 h7 h4
  have h19 : ¬ p true 0 3 := fun t => c359 h _x27 t h0 h16 h6 h14
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 0 4 := fun t => c4881 h t h20 h5 _x2
  have h22 : ¬ p false 3 5 := fun t => c644 h h20 _x2 _x13 _x20 h2 t
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c17 h h22 t)
  have h25 : ¬ p true 2 4 := fun t => c257 h _x27 h23 t h0 h7 h14
  have h26 : ¬ p true 1 4 := fun t => c251 h _x27 h23 t h10 h0 h4
  have h27 : ¬ p true 4 5 := fun t => c603 h _x27 h23 t h6 h7 h4
  have h28 : ¬ p true 3 4 := fun t => c15527 h h14 t h23 h4 _x27 h6 _x7
  exact c3528 h h8 h18 h17 h27 h26 h6 h28 h24 h25 h15 h10
theorem c15738 (_x37 : ¬ p true 3 4) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x20 : p false 4 6) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c15735 h t _x27 _x2 _x10 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 4 6 := fun t => c235 h _x27 _x24 h0 h1 _x30 t
  have h3 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : ¬ p true 0 4 := fun t => c251 h _x27 t _x30 h1 h0 h4
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h11
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : ¬ p false 1 6 := fun t => c546 h h6 h9 t h8 _x17 h14
  have h16 : ¬ p false 2 6 := fun t => c662 h h13 _x2 t _x20 h14 _x17
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : ¬ p true 2 5 := fun t => c359 h _x27 _x24 h0 t h10 h17
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c14018 h _x30 h2 h7 h19 h12 h0 h17 t _x24 h18 _x27 _x37)
  exact c363 h _x27 _x24 h20 h10 h1 h18
theorem c15739 (_x20 : p false 4 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c15736 h t _x27 _x2 _x10 _x7
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c15735 h t _x27 _x2 _x10 _x7)
  have h2 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h7
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 1 4 := fun t => c15737 h t _x20 _x13 _x27 _x2 _x10 _x7
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h10 h7 h11 t)
  have h14 : ¬ p true 0 4 := fun t => c251 h _x27 t h12 h10 h1 h5
  have h15 : ¬ p false 0 3 := fun t => c644 h t _x2 _x13 _x20 h3 h13
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h18 : ¬ p true 4 6 := fun t => c235 h _x27 h17 h1 h10 h12 t
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c15738 h t h17 h13 h12 _x20 _x27 _x2 _x10 _x7)
  have h20 : ¬ p true 0 2 := fun t => c195 h _x27 t h10 h12 h19 h5
  have h21 : ¬ p true 2 6 := fun t => c243 h _x27 h17 h19 h12 h10 t
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h23 : ¬ p false 3 4 := fun t => c662 h h9 _x2 h22 _x20 t h13
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c1215 h _x7 h11 _x10 t h15 h0 h23 h4)
  have h25 : ¬ p false 4 5 := fun t => c428 h _x2 h6 h24 h3 t _x13
  have h26 : ¬ p false 2 5 := fun t => c426 h h16 h6 h24 h3 t _x13
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c19 h h25 t)
  have h28 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  have h29 : ¬ p true 0 1 := fun t => c55 h h17 t h12 h27 h28 h1
  exact c7724 h h5 h29 h8 h1 h21 h28 h18 h20 h27 h14 h10 h12
theorem c15740 (_x4 : p false 0 4) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h6 : ¬ p false 2 6 := fun t => c396 h h4 h5 _x9 _x13 t h1
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c15735 h t _x27 _x2 _x10 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : ¬ p false 4 6 := fun t => c15739 h t _x13 _x27 _x2 _x10 _x7
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c751 h h8 h10 h9 h12 h14 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c428 h _x2 h5 t h1 h16 _x13
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p false 2 3 := fun t => c15736 h t _x27 _x2 _x10 _x7
  have h20 : ¬ p false 0 3 := fun t => c4881 h _x4 t h5 _x2
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p true 2 4 := fun t => c227 h _x27 h21 h2 h10 t h14
  have h23 : ¬ p true 2 5 := fun t => c359 h _x27 h21 h9 t h8 h18
  have h24 : ¬ p true 3 5 := fun t => c363 h _x27 h21 t h8 h10 h7
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h23)
  have h26 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h24)
  have h27 : ¬ p false 1 3 := fun t => c102 h _x4 _x2 h25 h26 t _x9
  have h28 : ¬ p false 0 6 := fun t => c10792 h _x9 h12 h10 h14 h5 h19 h26 h25 h22 t h2
  have h29 : ¬ p false 3 4 := fun t => c52 h _x2 h5 _x9 t h26 h25
  exact c1736 h h20 h27 h19 h29 h28 h17 h6 h13
theorem c15741 (_x9 : p false 1 4) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c15735 h t _x27 _x2 _x10 _x7)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p false 4 6 := fun t => c15739 h t _x13 _x27 _x2 _x10 _x7
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c751 h h3 h5 h4 h7 h9 t
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c428 h _x2 h2 t h1 h11 _x13
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t h14
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c396 h h16 h2 _x9 _x13 t h1
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p false 0 4 := fun t => c15740 h t _x9 _x13 _x27 _x2 _x10 _x7
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c205 h h20 t h4 h14 h13 h9
  have h22 : ¬ p true 2 4 := fun t => c257 h _x27 h20 t h4 h14 h13
  have h23 : ¬ p true 3 4 := fun t => c15527 h h13 t h20 h7 _x27 h3 _x7
  have h24 : ¬ p true 0 3 := fun t => c237 h h20 t h4 h5 h13 h9
  exact c15668 h h18 h20 h23 h24 h21 h4 h22 h9 _x27 h3 _x7
theorem c15742 (_x13 : p false 2 4) (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c15735 h t _x27 _x2 _x10 _x7)
  have h1 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 4 6 := fun t => c15739 h t _x13 _x27 _x2 _x10 _x7
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p false 1 4 := fun t => c15741 h t _x13 _x27 _x2 _x10 _x7
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 0 4 := fun t => c251 h _x27 t h8 h4 h0 h2
  have h10 : ¬ p true 0 3 := fun t => c235 h _x27 t h0 h4 h8 h6
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  exact c4881 h h11 h12 h3 _x2
theorem c15743 (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x31 : p true 1 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 0 1 := fun t => c287 h _x27 t _x31 _x35 _x33 _x39
  have h2 : ¬ p true 0 2 := fun t => c331 h _x27 t _x35 _x31 _x29 _x39
  have h3 : ¬ p true 1 6 := fun t => c359 h _x27 _x24 _x33 _x35 _x31 t
  have h4 : ¬ p true 2 6 := fun t => c351 h _x27 _x24 _x29 _x31 _x35 t
  exact c1149 h h1 h2 _x25 h0 h3 h4 _x41 _x42
theorem c15744 (_x27 : p true 0 6) (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 5 6 := fun t => c15728 h t _x27 _x2 _x10 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c15735 h t _x27 _x2 _x10 _x7)
  have h10 : ¬ p false 2 4 := fun t => c15742 h t _x27 _x2 _x10 _x7
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c255 h _x27 t h11 h6 h4 h1
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 0 3 := fun t => c4881 h h13 t h2 _x2
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c227 h _x27 h15 h4 h6 h11 t
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p true 2 5 := fun t => c15743 h t h16 h15 h12 h9 h7 _x27 h1 h3 h4
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 1 4 := fun t => c404 h _x2 h2 t h17 h8 h19
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c167 h _x27 t h21 h11 h9 h1
  have h23 : ¬ p true 0 2 := fun t => c211 h _x27 t h11 h21 h4 h1
  have h24 : ¬ p true 1 6 := fun t => c239 h _x27 h15 h9 h11 h21 t
  have h25 : ¬ p true 2 6 := fun t => c231 h _x27 h15 h4 h21 h11 t
  exact c1149 h h22 h23 h12 h5 h24 h25 h16 h7
theorem c15745 (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 6 := fun t => c15744 h t _x2 _x10 _x7
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h5 h4)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h5 h4)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t h5 h4
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h5 h4)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h5 h4)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h5 h4)
  have h13 : ¬ p true 2 6 := fun t => c819 h h3 h4 h1 t h12 h10
  have h14 : ¬ p false 0 4 := fun t => c4881 h t h11 h2 _x2
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : ¬ p false 4 6 := fun t => c12028 h h15 t _x7 h5 h4
  have h17 : ¬ p false 1 3 := fun t => c278 h h6 h2 t h8 h7 h15
  have h18 : ¬ p false 1 6 := fun t => c300 h h11 h2 t h15 h7 h8
  have h19 : ¬ p false 3 4 := fun t => c7031 h h11 h9 h7 _x10 t h16 h15 h2 _x7 h8 h6
  exact c1265 h _x7 h17 _x10 h18 h14 h9 h19 h16
theorem c15746 (_x20 : p false 4 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x12 : p false 2 3) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 0 2 := fun t => c15745 h t _x10 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c331 h _x27 h3 t h1 h0 h5
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 3 5 := fun t => c315 h _x27 h3 h11 h1 t h5
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c46 h h10 h8 t _x13 _x12 h13
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c195 h _x27 h3 h11 h15 t h5
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c38 h h10 h8 t h17 _x13 h7
  have h19 : ¬ p true 2 4 := fun t => c211 h _x27 h3 t h15 h0 h5
  have h20 : ¬ p false 0 6 := fun t => c734 h t h10 h13 _x12 _x13 _x20
  have h21 : ¬ p false 2 6 := fun t => c726 h h10 _x4 _x20 t _x12 h13
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c1365 h _x7 h18 h14 _x10 h20 h21 h4 t)
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : ¬ p false 0 3 := fun t => c676 h _x4 t _x12 h7 h22 _x20
  have h25 : ¬ p true 0 4 := fun t => c223 h t h3 h23 h5 h0 h15
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h27 : ¬ p true 5 6 := fun t => c317 h h26 h3 h11 h1 t h5
  exact c13572 h h19 h9 h5 h25 h6 h12 h27 h26 h3 h16 h11
theorem c15747 (_x20 : ¬ p false 4 6) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 0 2 := fun t => c15745 h t _x10 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c331 h _x27 h3 t h1 h0 h5
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h13 : ¬ p true 3 4 := fun t => c195 h _x27 h3 h11 h12 t h5
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c38 h h10 h8 t h14 _x13 h7
  have h16 : ¬ p true 3 5 := fun t => c315 h _x27 h3 h11 h1 t h5
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h19 : ¬ p true 0 3 := fun t => c197 h t h3 h11 h12 h18 h5
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 0 6 := fun t => c10875 h h14 _x7 h20 _x9 h8 _x20 h17 h7 _x13 t h10
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c1363 h _x7 h15 _x9 _x10 h21 h4 _x20 t)
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c1366 h _x7 h15 _x9 _x10 h21 t h4 _x20)
  exact c684 h h10 h20 h14 _x13 h23 h22
theorem c15748 (_x13 : p false 2 4) (_x12 : p false 2 3) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 0 2 := fun t => c15745 h t _x10 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c331 h _x27 h3 t h1 h0 h5
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 5 := fun t => c315 h _x27 h3 h8 h1 t h5
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c46 h h13 h11 t _x13 _x12 h10
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c195 h _x27 h3 h8 h15 t h5
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 1 3 := fun t => c38 h h13 h11 t h17 _x13 h7
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c15747 h t h14 _x13 _x27 _x10 _x7)
  have h20 : ¬ p false 0 6 := fun t => c734 h t h13 h10 _x12 _x13 h19
  have h21 : ¬ p false 1 6 := fun t => c422 h h13 h11 t h19 _x13 h7
  have h22 : ¬ p false 0 4 := fun t => c15746 h h19 t _x13 _x12 _x27 _x10 _x7
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c878 h h2 t h22 h20 _x7 h14 _x10 h21)
  have h24 : ¬ p false 5 6 := fun t => c672 h h13 h23 _x12 _x13 h19 t
  have h25 : ¬ p false 2 6 := fun t => c688 h h13 h23 h17 h19 t h7
  exact c1365 h _x7 h18 h14 _x10 h20 h25 h4 h24
theorem c15749 (_x12 : p false 2 3) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 0 2 := fun t => c15745 h t _x10 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c331 h _x27 h3 t h1 h0 h5
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 5 := fun t => c315 h _x27 h3 h8 h1 t h5
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c15748 h t _x12 _x27 _x10 _x7
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c255 h _x27 t h15 h8 h0 h5
  have h17 : ¬ p true 1 4 := fun t => c211 h _x27 h3 h15 t h0 h5
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h20 : ¬ p false 1 3 := fun t => c132 h h13 h18 h19 t _x12 h7
  have h21 : ¬ p false 3 4 := fun t => c50 h h13 h11 h19 t _x12 h7
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 5 6 := fun t => c757 h h1 h8 h15 h22 h5 t
  have h24 : ¬ p true 4 6 := fun t => c191 h _x27 h3 h8 h0 h22 t
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h26 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h24)
  have h27 : ¬ p false 0 3 := fun t => c524 h t h11 h19 h26 h25 h10
  have h28 : ¬ p false 2 6 := fun t => c402 h h13 h11 h19 h26 t h7
  exact c1430 h h2 _x7 h14 h28 h27 h20 h21 h4
theorem c15750 (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 0 2 := fun t => c15745 h t _x10 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c15749 h t _x27 _x10 _x7
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c323 h _x27 h3 h5 h0 h1 t
  have h7 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c331 h _x27 h3 t h1 h0 h8
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 3 5 := fun t => c315 h _x27 h3 h10 h1 t h8
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13572 h t h12 h8 _x25 h9 h11 h6 _x24 h3 _x37 h10)
  have h14 : ¬ p true 1 4 := fun t => c211 h _x27 h3 h13 t h0 h8
  have h15 : ¬ p true 4 6 := fun t => c227 h _x27 _x24 h0 h10 h13 t
  exact c1798 h _x25 h14 _x37 h15 h12 h9 h11 h6
theorem c15751 (_x25 : p true 0 4) (_x24 : p true 0 3) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 0 2 := fun t => c15745 h t _x10 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c15749 h t _x27 _x10 _x7
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c323 h _x27 h3 h5 h0 h1 t
  have h7 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c331 h _x27 h3 t h1 h0 h8
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 3 5 := fun t => c315 h _x27 h3 h10 h1 t h8
  have h12 : ¬ p true 4 6 := fun t => c229 h _x25 _x24 h0 h10 _x36 t
  exact c15546 h h8 h12 h9 h6 _x36 _x25 h11 h3 _x27 _x7
theorem c15752 (_x9 : p false 1 4) (_x32 : p true 1 6) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 0 2 := fun t => c15745 h t _x10 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c15749 h t _x27 _x10 _x7
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c323 h _x27 h3 h5 h0 h1 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 2 5 := fun t => c331 h _x27 h3 t h1 h0 h9
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h10)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : ¬ p true 3 5 := fun t => c315 h _x27 h3 h12 h1 t h9
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c396 h h17 h15 _x9 _x13 t h7
  have h19 : ¬ p false 0 3 := fun t => c48 h t h15 _x9 _x13 h11 h14
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : ¬ p true 0 4 := fun t => c15751 h t h21 h20 _x27 _x10 _x7
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c15750 h h22 t h21 _x27 _x10 _x7)
  have h24 : ¬ p true 1 4 := fun t => c195 h _x27 h3 h12 t h23 h9
  have h25 : ¬ p true 4 6 := fun t => c191 h _x27 h3 h12 h0 h23 t
  have h26 : ¬ p true 2 4 := fun t => c215 h _x27 h3 t h23 h0 _x32
  exact c1803 h h22 h24 h26 h25 h16 h10 h13 h6
theorem c15753 (_x30 : p true 1 4) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 0 2 := fun t => c15745 h t _x10 _x7
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c15749 h t _x27 _x10 _x7
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c323 h _x27 h3 h5 h0 h1 t
  have h7 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c331 h _x27 h3 t h1 h0 h8
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 3 5 := fun t => c315 h _x27 h3 h10 h1 t h8
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h13 : ¬ p true 0 4 := fun t => c251 h _x27 t _x30 h10 h5 h8
  have h14 : ¬ p true 4 6 := fun t => c203 h _x27 h3 h5 h0 _x30 t
  have h15 : ¬ p true 2 4 := fun t => c211 h _x27 h3 t _x30 h0 h8
  have h16 : ¬ p true 3 4 := fun t => c195 h _x27 h3 h10 _x30 t h8
  exact c1793 h h13 h15 h16 h14 h12 h9 h11 h6
theorem c15754 (_x13 : p false 2 4) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c15753 h t _x27 _x10 _x7
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 0 2 := fun t => c15745 h t _x10 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 2 3 := fun t => c15749 h t _x27 _x10 _x7
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c323 h _x27 h5 h7 h2 h3 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 5 := fun t => c331 h _x27 h5 t h3 h2 h11
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h15 : ¬ p true 3 5 := fun t => c315 h _x27 h5 h14 h3 t h11
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h18 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h18)
  have h20 : ¬ p false 2 6 := fun t => c396 h h19 h17 h1 _x13 t h9
  have h21 : ¬ p false 0 3 := fun t => c48 h t h17 h1 _x13 h13 h16
  have h22 : ¬ p true 1 6 := fun t => c15752 h h1 t _x13 _x27 _x10 _x7
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h20 t)
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h26 : ¬ p true 0 4 := fun t => c15751 h t h24 h23 _x27 _x10 _x7
  have h27 : ¬ p false 0 4 := fun t => c426 h t h17 h25 h9 h13 _x13
  exact c4 h h27 h26
theorem c15755 (_x3 : p false 0 3) (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p false 2 4 := fun t => c15754 h t _x27 _x10 _x7
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c255 h _x27 t h5 h1 h0 h3
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 1 4 := fun t => c15753 h t _x27 _x10 _x7
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h11 : ¬ p false 0 2 := fun t => c15745 h t _x10 _x7
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p false 2 3 := fun t => c15749 h t _x27 _x10 _x7
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c323 h _x27 h12 h14 h0 h10 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p true 2 5 := fun t => c331 h _x27 h12 t h10 h0 h3
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h19 : ¬ p true 3 5 := fun t => c315 h _x27 h12 h1 h10 t h3
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h22 : p false 0 6 := Classical.byContradiction (fun t => c8548 h h7 h13 h9 h16 h2 h18 h21 h20 t _x3)
  have h23 : ¬ p false 4 6 := fun t => c524 h _x3 h21 h9 t h16 h20
  have h24 : ¬ p false 3 4 := fun t => c514 h h22 h21 h9 t h20 h16
  have h25 : p true 4 6 := Classical.byContradiction (fun t => c20 h h23 t)
  have h26 : p true 3 4 := Classical.byContradiction (fun t => c16 h h24 t)
  exact c191 h _x27 h12 h1 h0 h26 h25
theorem c15756 (_x27 : p true 0 6) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c15745 h t _x10 _x7
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 3 5 := fun t => c315 h _x27 h1 h9 h5 t h3
  have h11 : ¬ p true 2 5 := fun t => c331 h _x27 h1 t h5 h6 h3
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : ¬ p false 2 3 := fun t => c15749 h t _x27 _x10 _x7
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c323 h _x27 h1 h15 h6 h5 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p true 1 4 := fun t => c15753 h t _x27 _x10 _x7
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c15754 h t _x27 _x10 _x7
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 0 4 := fun t => c255 h _x27 t h21 h9 h6 h3
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h24 : ¬ p false 0 3 := fun t => c15755 h t _x27 _x10 _x7
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h26 : p true 3 4 := Classical.byContradiction (fun t => c15750 h h22 t h25 _x27 _x10 _x7)
  have h27 : ¬ p true 4 6 := fun t => c227 h _x27 h25 h6 h9 h21 t
  have h28 : ¬ p true 1 6 := fun t => c215 h _x27 h1 h21 h26 h6 t
  have h29 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h27)
  have h30 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h28)
  have h31 : ¬ p false 1 3 := fun t => c508 h h23 h4 t h12 h17 h29
  have h32 : ¬ p false 3 4 := fun t => c542 h h8 h4 h30 h29 t h12
  have h33 : ¬ p false 2 6 := fun t => c402 h h8 h4 h19 h29 t h13
  exact c1430 h h0 _x7 h20 h33 h24 h31 h32 h2
theorem c15757 (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c15659 h t _x10 _x7)
  have h4 : ¬ p false 3 6 := fun t => c15715 h t _x10 _x7
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 0 6 := fun t => c15756 h t _x10 _x7
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 h6 h0)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t h6 h0)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t h6 h0
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t h6 h0)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t h6 h0)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t h6 h0)
  have h14 : ¬ p true 2 6 := fun t => c819 h h2 h0 h5 t h13 h11
  have h15 : ¬ p true 5 6 := fun t => c761 h h0 h1 h13 h11 t h5
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 4 6 := fun t => c12028 h h16 t _x7 h6 h0
  have h19 : ¬ p false 1 3 := fun t => c278 h h7 h3 t h9 h8 h16
  have h20 : ¬ p false 1 6 := fun t => c300 h h12 h3 t h16 h8 h9
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h22 : ¬ p false 3 4 := fun t => c7031 h h12 h10 h8 _x10 t h18 h16 h3 _x7 h9 h7
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c1262 h _x7 h19 _x10 h20 h10 h22 t h18)
  have h24 : ¬ p true 2 3 := fun t => c751 h h2 h1 t h5 h21 h11
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c1265 h _x7 h19 _x10 h20 t h10 h22 h18)
  have h26 : ¬ p false 2 3 := fun t => c680 h h25 h12 t h16 h17 h23
  exact c12 h h26 h24
theorem c15759 (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1799 h _x25 t _x37 _x41 h0 _x31 _x38 _x42)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c1794 h _x25 t _x37 _x41 h0 _x31 _x38 _x42)
  exact c211 h _x27 _x23 h2 h1 _x29 _x39
theorem c15760 (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c15759 h t _x37 _x41 _x31 _x38 _x39 _x42 _x23 _x27 h0)
  have h4 : ¬ p true 2 4 := fun t => c255 h _x27 h3 t h2 h0 _x39
  have h5 : ¬ p true 1 4 := fun t => c223 h h3 _x23 _x36 _x39 h0 t
  exact c1789 h h5 h4 _x37 _x41 h1 _x31 _x38 _x42
theorem c15761 (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c15760 h t _x41 _x31 _x38 _x36 _x39 _x42 _x23 _x27 _x7)
  have h4 : ¬ p true 0 4 := fun t => c261 h _x27 t h3 _x33 h2 _x32
  have h5 : ¬ p true 1 4 := fun t => c195 h _x27 _x23 h2 t h3 _x39
  have h6 : ¬ p true 2 4 := fun t => c215 h _x27 _x23 t h3 h0 _x32
  exact c1804 h h4 h5 h6 _x41 h1 _x31 _x38 _x42
theorem c15762 (_x35 : p true 2 5) (_x17 : p false 3 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : ¬ p false 0 2 := fun t => c92 h _x3 t _x13 _x9 h0 _x17
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c118 h h5 _x3 t _x13 _x9 h0
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 5 6 := fun t => c275 h _x27 _x22 h3 h7 _x35 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c576 h _x4 _x3 _x17 h10 t _x9
  have h12 : ¬ p false 3 6 := fun t => c584 h _x4 _x3 t h10 h0 _x9
  have h13 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 _x17 h10 t _x13
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : ¬ p true 3 5 := fun t => c305 h h2 _x22 h14 h15 t _x35
  have h18 : ¬ p true 1 5 := fun t => c287 h _x27 _x22 t _x35 h7 h15
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c15761 h t h18 h17 h16 h15 h14 h9 h2 h7 _x27 _x7)
  have h20 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 h3 h7 t h19
  have h21 : ¬ p true 0 4 := fun t => c193 h t h2 h8 h3 h15 h19
  have h22 : ¬ p true 3 4 := fun t => c191 h _x27 h2 h8 h3 t h19
  have h23 : ¬ p true 1 4 := fun t => c203 h _x27 h2 h7 h3 t h19
  exact c1809 h h21 h23 h20 h22 h4 h18 h17 h9
theorem c15763 (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1801 h _x25 t _x37 _x41 h0 _x31 _x35 _x38)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10698 h _x25 _x23 _x35 _x31 _x38 _x36 _x39 _x41 _x22 t h0)
  exact c211 h _x27 _x23 h2 h1 _x29 _x39
theorem c15764 (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 _x17 h0 t h4
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c15763 h t h6 _x41 _x31 _x38 _x37 _x39 _x35 _x23 _x22 _x27 h1)
  have h8 : ¬ p true 2 4 := fun t => c255 h _x27 h7 t h3 h1 _x39
  have h9 : ¬ p true 1 4 := fun t => c223 h h7 _x23 h6 _x39 h1 t
  exact c1791 h h9 h8 _x37 _x41 h2 _x31 _x35 _x38
theorem c15765 (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 5 := fun t => c311 h _x27 _x23 h2 h0 t _x42
  have h4 : ¬ p true 1 5 := fun t => c323 h _x27 _x23 _x33 h0 t _x42
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c15764 h t h4 h3 _x37 _x39 _x35 _x23 _x17 _x4 _x3 _x22 _x27 _x7)
  have h6 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 h0 _x33 t h5
  have h7 : ¬ p true 0 4 := fun t => c193 h t _x23 h2 h0 _x39 h5
  have h8 : ¬ p true 1 4 := fun t => c203 h _x27 _x23 _x33 h0 t h5
  exact c1811 h h7 h8 h6 _x37 h1 h4 _x35 h3
theorem c15766 (_x41 : ¬ p true 4 6) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c15638 h _x36 t _x35 _x39 _x42 _x23 _x27 _x33 _x22 _x7)
  have h2 : ¬ p true 1 5 := fun t => c315 h _x27 _x23 h0 t h1 _x39
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10644 h _x36 _x23 _x42 _x41 _x32 _x22 _x33 _x39 h1 t h3)
  have h6 : ¬ p true 0 4 := fun t => c255 h _x27 t h5 h0 h3 _x39
  have h7 : ¬ p true 1 4 := fun t => c211 h _x27 _x23 h5 t h3 _x39
  exact c1800 h h6 h7 _x37 _x41 h4 h2 _x35 _x42
theorem c15767 (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c15762 h t _x17 _x4 _x3 _x9 _x13 _x22 _x27 _x7
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : ¬ p false 0 2 := fun t => c92 h _x3 t _x13 _x9 h1 _x17
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c118 h h6 _x3 t _x13 _x9 h1
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 5 6 := fun t => c15765 h t _x37 _x39 h0 h3 _x17 _x4 h8 _x3 _x22 _x27 _x7
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c576 h _x4 _x3 _x17 h11 t _x9
  have h13 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 _x17 h11 t _x13
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c15638 h h15 t h0 _x39 h10 h3 _x27 h8 _x22 _x7)
  have h17 : ¬ p true 1 5 := fun t => c315 h _x27 h3 h9 t h16 _x39
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c15766 h t h15 h14 h10 _x37 _x39 h0 h3 h8 _x22 _x27 _x7)
  have h19 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 h4 h8 t h18
  have h20 : ¬ p true 0 4 := fun t => c193 h t h3 h9 h4 _x39 h18
  have h21 : ¬ p true 1 4 := fun t => c203 h _x27 h3 h8 h4 t h18
  exact c1810 h h20 h21 h19 _x37 h5 h17 h0 h10
theorem c15768 (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x39 : p true 3 6) (_x35 : ¬ p true 2 5) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 5 := fun t => c311 h _x27 _x23 h2 h0 t _x42
  have h4 : ¬ p true 1 5 := fun t => c323 h _x27 _x23 _x33 h0 t _x42
  exact c10698 h _x25 _x23 _x35 h4 h3 _x36 _x39 _x41 _x22 _x34 h1
theorem c15769 (_x39 : p true 3 6) (_x17 : p false 3 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c15762 h t _x17 _x4 _x3 _x9 _x13 _x22 _x27 _x7
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : ¬ p false 0 2 := fun t => c92 h _x3 t _x13 _x9 h2 _x17
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c118 h h7 _x3 t _x13 _x9 h2
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c15767 h t _x39 _x17 _x4 _x3 _x9 _x13 _x22 _x27 _x7)
  have h12 : ¬ p true 1 4 := fun t => c195 h _x27 h4 h10 t h11 _x39
  have h13 : ¬ p true 4 6 := fun t => c191 h _x27 h4 h10 h5 h11 t
  have h14 : ¬ p true 2 4 := fun t => c147 h _x27 _x22 h10 t h11 _x39
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 _x17 h1 t h15
  have h17 : ¬ p false 1 6 := fun t => c572 h _x4 _x3 _x17 h2 t h15
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p true 0 4 := fun t => c259 h _x27 t h11 h5 h10 h18
  have h21 : ¬ p true 5 6 := fun t => c15768 h t h20 h18 h14 h13 _x39 h0 h4 h9 _x22 _x27 _x7
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c1803 h h20 h12 h14 h13 h6 h0 t h21)
  exact c10644 h h18 h4 h21 h13 h19 _x22 h9 _x39 h22 h14 h5
theorem c15770 (_x17 : p false 3 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p false 2 3 := fun t => c118 h h2 _x3 t _x13 _x9 h3
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 0 2 := fun t => c92 h _x3 t _x13 _x9 h3 _x17
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c15762 h t _x17 _x4 _x3 _x9 _x13 _x22 _x27 _x7
  have h10 : ¬ p true 3 6 := fun t => c15769 h t _x17 _x4 _x3 _x9 _x13 _x22 _x27 _x7
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c582 h h2 _x3 h11 t _x9 h3
  have h13 : ¬ p false 5 6 := fun t => c584 h _x4 _x3 h11 t h3 _x9
  have h14 : ¬ p false 1 6 := fun t => c592 h h2 _x4 _x9 t h11 _x17
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 h0 h5 t h15
  have h19 : ¬ p true 3 4 := fun t => c191 h _x27 h8 h6 h0 t h15
  have h20 : ¬ p true 1 4 := fun t => c203 h _x27 h8 h5 h0 t h15
  have h21 : ¬ p true 0 4 := fun t => c205 h t h8 h5 h0 h17 h15
  have h22 : ¬ p true 3 5 := fun t => c311 h _x27 h8 h6 h0 t h16
  have h23 : ¬ p true 1 5 := fun t => c323 h _x27 h8 h5 h0 t h16
  exact c1811 h h21 h20 h18 h19 h1 h23 h9 h22
theorem c15771 (_x4 : p false 0 4) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p false 2 3 := fun t => c118 h h2 _x3 t _x13 _x9 h3
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 3 5 := fun t => c15770 h t _x4 _x3 _x9 _x13 h6 _x27 _x7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h8 t h0)
  have h11 : ¬ p true 5 6 := fun t => c263 h _x27 h6 h7 h5 h9 t
  have h12 : ¬ p false 2 6 := fun t => c492 h h10 h2 h3 _x9 _x13 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h15 : ¬ p false 3 4 := fun t => c8418 h h8 h13 h7 _x3 t h3 h0
  have h16 : ¬ p false 0 2 := fun t => c442 h h10 t _x13 _x9 h3 h13
  have h17 : ¬ p false 3 6 := fun t => c584 h _x4 _x3 t h13 h3 _x9
  have h18 : ¬ p true 2 5 := fun t => c279 h _x27 h6 h0 h9 t h14
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h23 : ¬ p true 4 6 := fun t => c191 h _x27 h20 h7 h0 h19 t
  have h24 : ¬ p true 2 4 := fun t => c147 h _x27 h6 h7 t h19 h21
  exact c10646 h h11 h23 _x1 h4 h17 h8 h22 h24 h10 h0
theorem c15772 (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 5 := fun t => c311 h _x27 _x23 h2 h0 t _x42
  have h4 : ¬ p true 1 5 := fun t => c323 h _x27 _x23 _x33 h0 t _x42
  have h5 : ¬ p true 2 5 := fun t => c285 h _x23 _x22 h0 _x39 _x42 t
  exact c1791 h _x30 _x34 _x37 _x41 h1 h4 h5 h3
theorem c15773 (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x33 : p true 2 3) (_x3 : p false 0 3) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p false 1 6 := fun t => c568 h h4 _x3 h5 h0 t h1
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c15772 h t _x37 _x30 _x41 _x34 _x39 _x23 _x33 _x22 _x27 _x7
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c684 h h4 _x3 h5 _x13 t h9
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c10644 h h11 _x23 h8 _x41 h7 _x22 _x33 _x39 t _x34 h2
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c15766 h _x41 h11 h7 h8 _x37 _x39 t _x23 _x33 _x22 _x27 _x7)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c15761 h _x41 t h12 h11 _x39 h7 h8 _x23 _x33 _x27 _x7)
  exact c287 h _x27 _x22 h14 h13 _x33 _x39
theorem c15774 (_x39 : p true 3 6) (_x17 : p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : ¬ p false 0 2 := fun t => c92 h _x3 t _x13 _x9 h0 _x17
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p false 0 4 := fun t => c15771 h t _x3 _x9 _x13 _x1 _x27 _x7
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c118 h h7 _x3 t _x13 _x9 h0
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 2 4 := fun t => c255 h _x27 h4 t h11 h5 _x39
  have h13 : ¬ p true 4 6 := fun t => c193 h h4 h2 h11 h5 _x39 t
  have h14 : ¬ p true 1 4 := fun t => c251 h _x27 h4 t h11 h9 _x39
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : ¬ p false 3 6 := fun t => c582 h h7 _x3 t h15 _x9 h0
  have h17 : ¬ p false 0 6 := fun t => c570 h t _x3 _x17 h0 _x9 h15
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c15773 h t h14 h13 h12 _x39 h2 h9 _x3 _x13 h10 _x27 _x7)
  have h19 : ¬ p true 2 6 := fun t => c259 h _x27 h4 h18 h5 h11 t
  have h20 : ¬ p true 1 6 := fun t => c199 h h4 h2 h11 t _x39 h18
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : ¬ p false 3 4 := fun t => c568 h h7 _x3 t h15 h22 h0
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c980 h _x1 h1 h3 h17 t h8 h23 h16)
  have h25 : ¬ p false 5 6 := fun t => c552 h h7 _x3 h24 _x9 h15 t
  have h26 : ¬ p true 5 6 := fun t => c14685 h h15 h9 h7 _x17 t h21 h4 _x9 h18 h24
  exact c21 h h25 h26
theorem c15775 (_x17 : p false 3 5) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c15771 h t _x3 _x9 _x13 _x1 _x27 _x7
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h6 : ¬ p false 2 3 := fun t => c118 h h4 _x3 t _x13 _x9 h5
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 3 6 := fun t => c15774 h t _x17 _x3 _x9 _x13 _x1 _x27 _x7
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c582 h h4 _x3 h10 t _x9 h5
  have h12 : ¬ p false 2 6 := fun t => c832 h h5 _x9 _x13 t h10 _x17
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  exact c157 h h1 h8 h2 h7 h14 h13
theorem c15776 (_x3 : p false 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 2 3 := fun t => c118 h h4 _x3 t _x13 _x9 h1
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p false 0 4 := fun t => c15771 h t _x3 _x9 _x13 _x1 _x27 _x7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p false 3 5 := fun t => c15775 h t _x3 _x9 _x13 _x1 _x27 _x7
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h10 t h2)
  have h13 : ¬ p true 5 6 := fun t => c263 h _x27 h0 h5 h7 h11 t
  have h14 : ¬ p false 2 6 := fun t => c492 h h12 h4 h1 _x9 _x13 t
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : ¬ p false 3 4 := fun t => c8418 h h10 h15 h5 _x3 t h1 h2
  have h18 : ¬ p true 3 4 := fun t => c259 h _x27 h9 t h2 h5 h16
  exact c16 h h17 h18
theorem c15777 (_x42 : p true 5 6) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 5 := fun t => c285 h _x23 _x22 h0 _x39 _x42 t
  have h3 : ¬ p true 1 5 := fun t => c317 h _x24 _x23 h1 t _x42 _x39
  exact c15763 h _x25 _x36 _x41 h3 _x38 _x37 _x39 h2 _x23 _x22 _x27 h0
theorem c15778 (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 3 5 := fun t => c5792 h _x12 h0 t _x23
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 2 6 := fun t => c726 h h3 _x4 h4 t _x12 _x17
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c15777 h t h6 _x41 _x25 _x37 _x39 h1 _x23 _x24 _x22 _x27 _x7
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c15759 h _x25 _x37 _x41 t h1 _x39 h7 _x23 _x27 h0)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c15539 h _x25 h7 _x24 t _x39 h6 h1 _x23 _x27 _x22 _x7)
  exact c331 h _x27 _x23 h9 h8 h0 _x39
theorem c15779 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 5 := fun t => c285 h _x23 _x22 h0 _x39 _x42 t
  have h4 : ¬ p true 1 5 := fun t => c317 h _x24 _x23 h2 t _x42 _x39
  exact c1811 h _x25 _x30 _x34 _x37 h1 h4 h3 _x38
theorem c15780 (_x25 : ¬ p true 0 4) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 3 5 := fun t => c5792 h _x12 h0 t _x23
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c15778 h t _x25 _x37 _x39 _x23 _x4 _x12 _x17 _x24 _x22 _x27 _x7)
  have h5 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h0 h3 t h4
  have h6 : ¬ p true 1 4 := fun t => c197 h _x24 _x23 h3 t h4 _x39
  have h7 : ¬ p true 5 6 := fun t => c15779 h t h6 h5 _x25 _x37 _x39 h1 _x23 _x24 _x22 _x7
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c1809 h _x25 h6 h5 _x37 h2 t h1 h7)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c13572 h h5 h2 _x39 _x25 t h1 h7 _x24 _x23 _x37 h3)
  exact c331 h _x27 _x23 h9 h8 h0 _x39
theorem c15781 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 5 := fun t => c285 h _x23 _x22 h0 _x39 _x42 t
  have h4 : ¬ p true 1 5 := fun t => c317 h _x24 _x23 h2 t _x42 _x39
  exact c1791 h _x30 _x34 _x37 _x41 h1 h4 h3 _x38
theorem c15782 (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 3 5 := fun t => c5792 h _x12 h0 t _x23
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c15780 h t _x37 _x39 _x23 _x4 _x12 _x17 _x24 _x22 _x27 _x7)
  have h6 : ¬ p true 2 4 := fun t => c255 h _x27 h5 t h4 h0 _x39
  have h7 : ¬ p true 4 6 := fun t => c193 h h5 _x23 h4 h0 _x39 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c726 h h3 _x4 h8 t _x12 _x17
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c223 h h5 _x23 h10 _x39 h0 t
  have h12 : ¬ p true 5 6 := fun t => c15781 h t h11 h7 h6 _x37 _x39 h1 _x23 _x24 _x22 _x7
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c15760 h _x37 h7 t h1 h10 _x39 h12 _x23 _x27 _x7)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c15546 h _x39 h7 t h12 h10 h5 h1 _x23 _x27 _x7)
  exact c331 h _x27 _x23 h14 h13 h0 _x39
theorem c15783 (_x42 : p true 5 6) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 5 := fun t => c285 h _x23 _x22 h0 _x39 _x42 t
  have h4 : ¬ p true 1 5 := fun t => c317 h _x24 _x23 h2 t _x42 _x39
  exact c10698 h _x25 _x23 h3 h4 _x38 _x36 _x39 _x41 _x22 _x34 h1
theorem c15784 (_x39 : p true 3 6) (_x23 : p true 0 2) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 3 5 := fun t => c5792 h _x12 h0 t _x23
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c15782 h t _x39 _x23 _x4 _x12 _x17 _x24 _x22 _x27 _x7)
  have h6 : ¬ p true 1 4 := fun t => c195 h _x27 _x23 h4 t h5 _x39
  have h7 : ¬ p true 4 6 := fun t => c191 h _x27 _x23 h4 h0 h5 t
  have h8 : ¬ p true 2 4 := fun t => c147 h _x27 _x22 h4 t h5 _x39
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h10 : ¬ p false 2 6 := fun t => c726 h h3 _x4 h9 t _x12 _x17
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 0 4 := fun t => c259 h _x27 t h5 h0 h4 h11
  have h13 : ¬ p true 5 6 := fun t => c15783 h t h12 h11 h8 h7 _x39 h1 _x23 _x24 _x22 _x7
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c10696 h h12 t h1 _x23 h13 h11 _x39 h7 _x22 h8 h2)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c1804 h h12 h6 h8 h7 h2 t h1 h13)
  exact c331 h _x27 _x23 h14 h15 h0 _x39
theorem c15785 (_x4 : p false 0 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 0 2 := fun t => c88 h _x4 t _x12 _x17 h0 _x9
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c5792 h _x12 h1 t h6
  have h8 : ¬ p true 3 6 := fun t => c15784 h t h6 _x4 _x12 _x17 _x24 _x22 _x27 _x7
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c828 h h0 _x9 _x13 _x12 h9 t
  have h11 : ¬ p false 2 6 := fun t => c832 h h0 _x9 _x13 t h9 _x17
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : ¬ p true 2 5 := fun t => c347 h _x27 _x24 h1 h4 t h12
  have h15 : ¬ p true 1 5 := fun t => c345 h _x24 h6 h13 h12 t h1
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : ¬ p false 4 6 := fun t => c728 h h3 _x4 t h9 _x12 h16
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h1 h4 t h18
  have h20 : ¬ p true 3 4 := fun t => c191 h _x27 h6 h4 h1 t h18
  have h21 : ¬ p true 1 4 := fun t => c225 h _x24 h6 h13 h18 t h1
  have h22 : ¬ p true 0 4 := fun t => c229 h t _x24 h1 h4 h13 h18
  exact c1811 h h22 h21 h19 h20 h2 h15 h14 h7
theorem c15786 (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 4 := fun t => c255 h _x27 _x25 t h1 h0 _x39
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : ¬ p false 0 2 := fun t => c86 h h5 t _x12 h6 _x9 h3
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c5792 h _x12 h0 t h8
  have h10 : ¬ p true 4 6 := fun t => c193 h _x25 h8 h1 h0 _x39 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 2 6 := fun t => c846 h h3 _x9 h11 t _x12 _x17
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c223 h _x25 h8 h13 _x39 h0 t
  have h15 : ¬ p true 5 6 := fun t => c15781 h t h14 h10 h2 _x37 _x39 h9 h8 _x24 _x22 _x7
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c15760 h _x37 h10 t h9 h13 _x39 h15 h8 _x27 _x7)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c15546 h _x39 h10 t h15 h13 _x25 h9 h8 _x27 _x7)
  exact c331 h _x27 h8 h17 h16 h0 _x39
theorem c15787 (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x41 : p true 4 6) (_x36 : ¬ p true 2 6) (_x37 : p true 3 4) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 4 5 := fun t => c513 h _x25 _x22 _x29 _x39 _x42 t
  have h2 : ¬ p true 1 5 := fun t => c537 h _x24 _x22 t _x42 _x41 _x37
  have h3 : ¬ p true 3 5 := fun t => c509 h _x25 _x22 _x29 t _x42 _x41
  exact c1546 h _x23 _x33 _x34 _x36 h0 h2 h3 h1
theorem c15788 (_x39 : p true 3 6) (_x33 : ¬ p true 2 3) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p false 0 4 := fun t => c15785 h t h0 _x17 _x24 _x9 _x13 _x22 _x27 _x7
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 2 4 := fun t => c255 h _x27 h2 t h6 h4 _x39
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c15786 h t _x39 h2 h0 _x17 _x24 _x9 _x22 _x27 _x7)
  have h9 : ¬ p true 2 6 := fun t => c259 h _x27 h2 h8 h4 h6 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c846 h h3 _x9 t h10 h0 _x17
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c193 h h2 t h6 h4 _x39 h12
  have h14 : ¬ p true 5 6 := fun t => c15787 h t h13 h12 h9 h8 h7 _x39 h2 _x33 _x24 _x22 h4
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p true 1 6 := fun t => c10846 h h14 _x39 _x24 h2 h8 h9 t h6 _x22 h12 h7 h5
  have h17 : ¬ p false 1 6 := fun t => c826 h t _x9 _x13 h0 _x17 h15
  exact c11 h h17 h16
theorem c15789 (_x33 : ¬ p true 2 3) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p false 0 4 := fun t => c15785 h t h3 _x17 _x24 _x9 _x13 _x22 _x27 _x7
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 3 6 := fun t => c15788 h t _x33 _x17 _x24 _x9 _x13 _x22 _x27 _x7
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c828 h h0 _x9 _x13 h3 h7 t
  have h9 : ¬ p false 2 6 := fun t => c832 h h0 _x9 _x13 t h7 _x17
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : ¬ p true 2 5 := fun t => c347 h _x27 _x24 h1 h2 t h10
  have h13 : ¬ p true 4 6 := fun t => c229 h h5 _x24 h1 h2 h11 t
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  exact c848 h h0 _x9 h15 h7 h3 h14
theorem c15790 (_x37 : ¬ p true 3 4) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c1801 h _x25 t _x37 _x41 _x26 _x31 _x35 _x38)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1796 h _x25 t _x37 _x41 _x26 _x31 _x35 _x38)
  exact c167 h _x27 _x22 h0 h1 _x33 _x39
theorem c15791 (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 _x33 h5 t _x42
  have h7 : ¬ p true 3 5 := fun t => c263 h _x27 _x22 h5 _x33 t _x42
  have h8 : ¬ p true 2 5 := fun t => c275 h _x27 _x22 h2 _x33 t _x42
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c15790 h t h8 h7 h6 _x41 _x25 _x39 _x33 _x22 _x27 h3)
  have h10 : ¬ p true 2 4 := fun t => c147 h _x27 _x22 h5 t h9 _x39
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c1806 h _x25 t h10 _x41 h3 h6 h8 h7)
  have h12 : ¬ p true 0 2 := fun t => c195 h _x27 t h5 h11 h9 _x39
  have h13 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 h9 h11 h5 t
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  exact c462 h h4 h14 h15 h0 _x9 h1
theorem c15792 (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c1794 h _x25 _x34 _x37 _x41 _x26 t _x38 _x42)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1793 h _x25 _x34 _x37 _x41 _x26 t _x38 _x42)
  exact c287 h _x27 _x22 h0 h1 _x33 _x39
theorem c15793 (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c15792 h t _x34 _x37 _x42 _x41 _x25 _x39 _x33 _x22 _x27 h1)
  have h4 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 h3 t h2 _x36
  have h5 : ¬ p true 2 5 := fun t => c267 h _x27 _x22 h2 t h3 _x39
  exact c1795 h _x25 _x34 _x37 _x41 h1 h4 h5 _x42
theorem c15794 (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15791 h t _x41 _x25 _x39 _x33 _x24 _x9 _x22 _x27 _x7
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 2 6 := fun t => c462 h h5 _x2 t h1 _x9 h2
  have h8 : ¬ p false 1 6 := fun t => c448 h h5 _x2 _x13 h1 t h2
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c15793 h t h9 _x37 h0 _x41 _x25 _x39 _x33 _x24 _x22 _x27 _x7)
  have h12 : ¬ p true 1 4 := fun t => c239 h _x27 _x24 _x33 h11 t h10
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14383 h h12 t h0 _x25 h10 _x33 h4 _x22 _x24 h9 _x27 _x37 h6)
  have h14 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t h13 h6 h10
  have h15 : ¬ p true 1 5 := fun t => c287 h _x27 _x22 t h13 _x33 _x39
  exact c1799 h _x25 h12 _x37 _x41 h4 h15 h14 h0
theorem c15795 (_x34 : ¬ p true 2 4) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c15792 h t _x34 _x37 _x42 _x41 _x25 _x39 _x33 _x22 _x27 h1)
  have h4 : ¬ p true 1 5 := fun t => c315 h _x27 _x23 h2 t h3 _x39
  have h5 : ¬ p true 2 5 := fun t => c267 h _x27 _x22 h2 t h3 _x39
  exact c1795 h _x25 _x34 _x37 _x41 h1 h4 h5 _x42
theorem c15796 (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c15759 h _x25 _x37 _x41 t _x38 _x39 _x42 _x23 _x27 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1798 h _x25 _x30 _x37 _x41 h0 t _x38 _x42)
  exact c287 h _x27 _x22 h1 h2 _x33 _x39
theorem c15797 (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15791 h t _x41 _x25 _x39 _x33 _x24 _x9 _x22 _x27 _x7
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 0 2 := fun t => c15794 h t _x37 _x41 _x25 _x39 _x33 _x24 _x9 _x13 _x22 _x27 _x7
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c15795 h t h5 _x37 h0 _x41 _x25 _x39 _x33 _x22 _x27 _x7)
  have h7 : ¬ p true 1 4 := fun t => c211 h _x27 h5 h6 t h1 _x39
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c15796 h t h7 h5 _x37 h0 _x41 _x25 _x39 _x33 _x22 _x27 h1)
  have h9 : ¬ p true 1 5 := fun t => c315 h _x27 h5 h3 t h8 _x39
  have h10 : ¬ p true 2 5 := fun t => c267 h _x27 _x22 h3 t h8 _x39
  exact c1800 h _x25 h7 _x37 _x41 h2 h9 h10 h0
theorem c15798 (_x30 : p true 1 4) (_x37 : p true 3 4) (_x20 : p false 4 6) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 0 2 := fun t => c195 h _x27 t h4 _x30 _x37 _x39
  have h6 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 _x30 h4 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  exact c462 h h3 h7 h8 _x20 _x9 h0
theorem c15799 (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1803 h _x25 _x30 _x34 _x41 _x26 t _x38 _x42)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c1804 h _x25 _x30 _x34 _x41 _x26 t _x38 _x42)
  exact c287 h _x27 _x22 h1 h0 _x33 _x39
theorem c15800 (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p true 5 6 := fun t => c15791 h t _x41 _x25 _x39 _x33 _x24 _x9 _x22 _x27 _x7
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c15797 h t _x41 _x25 _x39 _x33 _x24 _x9 _x13 _x22 _x27 _x7)
  have h8 : ¬ p true 2 4 := fun t => c147 h _x27 _x22 h4 t h7 _x39
  have h9 : ¬ p true 1 4 := fun t => c15798 h t h7 h5 _x39 _x24 _x9 _x27 _x7
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c15799 h t h9 h8 h6 _x41 _x25 _x39 _x33 _x22 _x27 h2)
  have h11 : ¬ p true 2 5 := fun t => c267 h _x27 _x22 h4 t h10 _x39
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c1805 h _x25 h9 h8 _x41 h2 t h11 h6)
  have h13 : ¬ p true 0 2 := fun t => c315 h _x27 t h4 h12 h10 _x39
  have h14 : ¬ p true 2 6 := fun t => c291 h _x27 _x22 h12 h10 _x33 t
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  exact c462 h h3 h15 h16 h5 _x9 h0
theorem c15801 (_x42 : p true 5 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 _x33 h2 t _x42
  have h4 : ¬ p true 3 5 := fun t => c263 h _x27 _x22 h2 _x33 t _x42
  have h5 : ¬ p true 2 5 := fun t => c275 h _x27 _x22 h0 _x33 t _x42
  exact c1811 h _x25 _x30 _x34 _x37 h1 h3 h5 h4
theorem c15802 (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1808 h _x25 _x30 _x34 _x37 _x26 t _x38 _x42)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c1809 h _x25 _x30 _x34 _x37 _x26 t _x38 _x42)
  exact c287 h _x27 _x22 h1 h0 _x33 _x39
theorem c15803 (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c15800 h t _x25 _x39 _x33 _x24 _x9 _x13 _x22 _x27 _x7)
  have h6 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 h1 _x33 t h5
  have h7 : ¬ p true 3 4 := fun t => c143 h _x27 _x22 h3 _x33 t h5
  have h8 : ¬ p true 1 4 := fun t => c235 h _x27 _x24 _x33 h3 t h5
  have h9 : ¬ p true 5 6 := fun t => c15801 h t h8 h7 h6 _x25 _x33 _x24 _x22 _x27 _x7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c15802 h t h9 h8 h7 h6 _x25 _x39 _x33 _x22 _x27 h2)
  have h12 : ¬ p true 2 5 := fun t => c267 h _x27 _x22 h3 t h11 _x39
  have h13 : ¬ p true 2 6 := fun t => c14382 h h6 h8 h12 h9 _x25 h2 _x24 t _x27 h7 h3
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c1810 h _x25 h8 h6 h7 h2 t h12 h9)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : ¬ p true 0 2 := fun t => c315 h _x27 t h3 h14 h11 _x39
  have h17 : ¬ p false 0 2 := fun t => c464 h h4 t h15 h10 h0 _x9
  exact c2 h h17 h16
theorem c15804 (_x42 : p true 5 6) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 0 3 := fun t => c15776 h t _x9 _x13 _x1 _x27 _x7
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c15789 h t _x17 h3 _x9 _x13 h1 _x27 _x7)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c15803 h t _x39 h4 h3 _x9 _x13 h1 _x27 _x7)
  have h6 : ¬ p true 4 6 := fun t => c145 h h5 h1 h0 h4 _x39 t
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h9 : ¬ p true 2 4 := fun t => c255 h _x27 h5 t h0 h8 _x39
  have h10 : ¬ p true 1 4 := fun t => c251 h _x27 h5 t h0 h4 _x39
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h8
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p true 1 5 := fun t => c355 h _x27 h3 h4 h0 t _x42
  have h15 : ¬ p true 3 5 := fun t => c263 h _x27 h1 h0 h4 t _x42
  have h16 : ¬ p true 2 5 := fun t => c275 h _x27 h1 h8 h4 t _x42
  have h17 : ¬ p true 4 5 := fun t => c513 h h5 h1 h8 _x39 _x42 t
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c1791 h h10 h9 t h6 h12 h14 h16 h15)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h20 : ¬ p true 2 6 := fun t => c259 h _x27 h5 h18 h8 h0 t
  have h21 : ¬ p true 1 6 := fun t => c261 h _x27 h5 h18 h4 h0 t
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : ¬ p false 0 6 := fun t => c492 h t h13 h11 _x9 _x13 h22
  have h25 : ¬ p false 3 6 := fun t => c832 h h11 _x9 _x13 h22 t _x17
  have h26 : ¬ p false 2 3 := fun t => c846 h h11 _x9 h7 h22 t _x17
  have h27 : ¬ p false 1 3 := fun t => c14685 h h7 h4 h13 _x17 _x42 h22 h5 _x9 h18 t
  have h28 : ¬ p false 0 4 := fun t => c480 h h13 t _x13 h22 h23 h11
  have h29 : ¬ p false 3 4 := fun t => c856 h h23 h11 _x17 t _x13 h22
  exact c8452 h _x1 h24 h26 h27 _x9 h19 h25 h28 h29 h22 h23
theorem c15805 (_x38 : ¬ p true 3 5) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1788 h _x30 _x34 _x37 _x41 _x26 t _x38 _x42)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c1789 h _x30 _x34 _x37 _x41 _x26 t _x38 _x42)
  exact c287 h _x27 _x22 h1 h0 _x33 _x39
theorem c15806 (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c15805 h t _x37 _x42 _x41 _x34 _x30 _x39 _x33 _x22 _x27 h3)
  have h7 : ¬ p true 2 5 := fun t => c267 h _x27 _x22 h5 t h6 _x39
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c1790 h _x30 _x34 _x37 _x41 h3 t h7 _x42)
  have h9 : ¬ p true 0 2 := fun t => c315 h _x27 t h5 h8 h6 _x39
  have h10 : ¬ p true 2 6 := fun t => c291 h _x27 _x22 h8 h6 _x33 t
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  exact c462 h h4 h11 h12 h0 _x9 h1
theorem c15807 (_x39 : p true 3 6) (_x17 : p false 3 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 0 3 := fun t => c15776 h t _x9 _x13 _x1 _x27 _x7
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c15789 h t _x17 h2 _x9 _x13 h0 _x27 _x7)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c15803 h t _x39 h3 h2 _x9 _x13 h0 _x27 _x7)
  have h10 : ¬ p true 1 4 := fun t => c251 h _x27 h9 t h8 h3 _x39
  have h11 : ¬ p true 2 4 := fun t => c255 h _x27 h9 t h8 h5 _x39
  have h12 : ¬ p true 4 6 := fun t => c145 h h9 h0 h8 h3 _x39 t
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p true 5 6 := fun t => c15804 h t _x39 _x17 _x9 _x13 _x1 _x27 _x7
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c15806 h t h14 h12 h11 h10 _x39 h3 _x9 h0 _x27 _x7)
  have h17 : ¬ p true 2 6 := fun t => c259 h _x27 h9 h16 h5 h8 t
  have h18 : ¬ p true 1 6 := fun t => c261 h _x27 h9 h16 h3 h8 t
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : ¬ p false 0 6 := fun t => c492 h t h7 h4 _x9 _x13 h19
  have h22 : ¬ p false 3 6 := fun t => c832 h h4 _x9 _x13 h19 t _x17
  have h23 : ¬ p false 2 3 := fun t => c846 h h4 _x9 h13 h19 t _x17
  have h24 : ¬ p false 1 3 := fun t => c816 h _x9 t _x17 h15 h19 _x13
  have h25 : ¬ p false 0 2 := fun t => c462 h h7 t h19 h13 _x9 h4
  have h26 : ¬ p false 0 4 := fun t => c480 h h7 t _x13 h19 h20 h4
  have h27 : ¬ p false 3 4 := fun t => c856 h h20 h4 _x17 t _x13 h19
  exact c980 h _x1 h25 h26 h21 h24 h23 h27 h22
theorem c15808 (_x37 : ¬ p true 3 4) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c1796 h _x25 t _x37 _x41 _x26 _x31 _x35 _x38)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c1801 h _x25 t _x37 _x41 _x26 _x31 _x35 _x38)
  exact c239 h _x27 _x24 _x33 h0 h1 _x32
theorem c15809 (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 _x33 h2 t _x42
  have h4 : ¬ p true 3 5 := fun t => c263 h _x27 _x22 h2 _x33 t _x42
  have h5 : ¬ p true 2 5 := fun t => c275 h _x27 _x22 h0 _x33 t _x42
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c15808 h t h5 h4 h3 _x41 _x32 _x25 _x33 _x24 _x27 h1)
  have h7 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 h0 h6 t _x36
  have h8 : ¬ p true 1 4 := fun t => c243 h _x27 _x24 h6 t h2 _x36
  exact c1806 h _x25 h8 h7 _x41 h1 h3 h5 h4
theorem c15810 (_x38 : ¬ p true 3 5) (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1793 h _x25 _x34 _x37 _x41 h0 t _x38 _x42)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c1794 h _x25 _x34 _x37 _x41 h0 t _x38 _x42)
  exact c351 h _x27 _x24 _x29 h2 h1 _x36
theorem c15811 (_x34 : ¬ p true 2 4) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c15810 h t _x34 _x37 _x42 _x41 _x25 _x36 _x24 _x27 h0)
  have h4 : ¬ p true 2 5 := fun t => c279 h _x27 _x22 h0 h3 t _x36
  have h5 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 h3 t h2 _x36
  exact c1795 h _x25 _x34 _x37 _x41 h1 h5 h4 _x42
theorem c15812 (_x37 : ¬ p true 3 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15809 h t _x41 _x32 _x25 _x36 _x33 _x24 _x22 _x27 _x7
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c15811 h t _x37 h0 _x41 _x25 _x36 _x24 _x22 _x27 _x7)
  have h5 : ¬ p true 1 4 := fun t => c239 h _x27 _x24 _x33 h4 t _x32
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14383 h h5 t h0 _x25 _x32 _x33 h2 _x22 _x24 _x36 _x27 _x37 h3)
  have h7 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t h6 h3 _x32
  have h8 : ¬ p true 1 5 := fun t => c351 h _x27 _x24 h1 t h6 _x36
  exact c1799 h _x25 h5 _x37 _x41 h2 h8 h7 h0
theorem c15813 (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x27 : p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c1804 h _x25 _x30 _x34 _x41 _x26 t _x38 _x42)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c1803 h _x25 _x30 _x34 _x41 _x26 t _x38 _x42)
  exact c359 h _x27 _x24 _x33 h1 h0 _x32
theorem c15814 (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 5 6 := fun t => c15809 h t _x41 _x32 _x25 _x36 _x33 _x24 _x22 _x27 _x7
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c15812 h t _x41 _x32 _x25 _x36 _x33 _x24 _x22 _x27 _x7)
  have h5 : ¬ p true 2 4 := fun t => c159 h _x27 _x22 h0 h4 t _x36
  have h6 : ¬ p true 1 4 := fun t => c243 h _x27 _x24 h4 t h2 _x36
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c15813 h t h6 h5 h3 _x41 _x32 _x25 _x33 _x24 _x27 h1)
  have h8 : ¬ p true 2 5 := fun t => c279 h _x27 _x22 h0 h7 t _x36
  have h9 : ¬ p true 1 5 := fun t => c363 h _x27 _x24 h7 t h2 _x36
  exact c1805 h _x25 h6 h5 _x41 h1 h9 h8 h3
theorem c15815 (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x18 : p false 3 6) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 1 6 := fun t => c592 h h2 h4 _x9 t _x18 _x17
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c15814 h t h6 _x25 _x36 _x33 _x24 _x22 _x27 _x7)
  have h8 : ¬ p true 2 4 := fun t => c155 h _x27 _x22 h0 _x33 t h7
  have h9 : ¬ p true 3 4 := fun t => c143 h _x27 _x22 h3 _x33 t h7
  have h10 : ¬ p true 1 4 := fun t => c235 h _x27 _x24 _x33 h3 t h7
  have h11 : ¬ p true 2 5 := fun t => c14403 h t h8 _x22 h10 _x33 h6 _x25 h1 _x24 _x27 h9 h3
  have h12 : ¬ p true 5 6 := fun t => c15801 h t h10 h9 h8 _x25 _x33 _x24 _x22 _x27 _x7
  exact c14382 h h8 h10 h11 h12 _x25 h1 _x24 _x36 _x27 h9 h3
theorem c15816 (_x42 : p true 5 6) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c15789 h t _x17 _x24 _x9 _x13 _x22 _x27 _x7)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : ¬ p false 2 6 := fun t => c832 h h2 _x9 _x13 t _x18 _x17
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c15815 h t h4 _x18 h1 _x17 _x24 _x9 _x22 _x27 _x7)
  have h6 : ¬ p true 4 6 := fun t => c157 h h5 _x22 h0 h1 h4 t
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 3 4 := fun t => c259 h _x27 h5 t h0 h7 h4
  have h9 : ¬ p true 1 4 := fun t => c253 h _x27 h5 t h0 h1 h4
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h11 : ¬ p true 2 5 := fun t => c275 h _x27 _x22 h0 h1 t _x42
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c14387 h _x42 h11 h9 h6 t h1 h10 _x22 _x24 h4 _x27 h8 h7)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h14 : ¬ p true 1 6 := fun t => c233 h h5 _x24 h0 t h4 h12
  have h15 : ¬ p false 1 6 := fun t => c830 h t _x9 _x13 h13 _x17 _x18
  exact c11 h h15 h14
theorem c15817 (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 3 5 := fun t => c279 h _x27 _x22 _x29 t _x35 _x36
  have h2 : ¬ p true 1 5 := fun t => c351 h _x27 _x24 _x29 t _x35 _x36
  exact c1789 h _x30 _x34 _x37 _x41 h0 h2 h1 _x42
theorem c15818 (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 2 5 := fun t => c15817 h t _x34 _x42 _x41 _x37 _x30 _x36 _x24 _x22 _x27 h0
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c1788 h _x30 _x34 _x37 _x41 h1 h3 t _x42)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c1790 h _x30 _x34 _x37 _x41 h1 t h3 _x42)
  exact c363 h _x27 _x24 h4 h5 h2 _x36
theorem c15819 (_x17 : p false 3 5) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 3 := fun t => c15776 h t _x9 _x13 _x1 _x27 _x7
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c15789 h t _x17 h1 _x9 _x13 h2 _x27 _x7)
  have h9 : ¬ p true 3 6 := fun t => c15807 h t _x17 _x9 _x13 _x1 _x27 _x7
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c832 h h3 _x9 _x13 t h10 _x17
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c15815 h t h12 h10 h8 _x17 h1 _x9 h2 _x27 _x7)
  have h14 : ¬ p true 1 4 := fun t => c253 h _x27 h13 t h4 h8 h12
  have h15 : ¬ p true 3 4 := fun t => c259 h _x27 h13 t h4 h7 h12
  have h16 : ¬ p true 4 6 := fun t => c157 h h13 h2 h4 h8 h12 t
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h18 : ¬ p false 0 6 := fun t => c612 h t h6 h3 _x9 h17 h10
  have h19 : ¬ p true 5 6 := fun t => c15816 h t h10 _x17 h1 _x9 _x13 h2 _x27 _x7
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c828 h h3 _x9 _x13 t h10 h20
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c15818 h t h19 h16 h15 h14 h12 h1 h2 _x27 _x7)
  have h23 : ¬ p true 1 6 := fun t => c233 h h13 h1 h4 t h12 h22
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 0 4 := fun t => c600 h h6 t h17 h10 h24 h3
  have h26 : ¬ p false 2 5 := fun t => c852 h h24 h3 t _x13 h17 h10
  exact c929 h _x1 h0 h25 h18 _x7 h21 h26 h11
theorem c15820 (_x25 : ¬ p true 0 4) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 5 := fun t => c15819 h t _x9 _x13 _x1 _x27 _x7
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h0 t h2)
  have h5 : ¬ p false 0 3 := fun t => c15776 h t _x9 _x13 _x1 _x27 _x7
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c492 h h4 h10 h3 _x9 _x13 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c273 h h6 h7 h8 h12 t h1
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c442 h h4 t _x13 _x9 h3 h14
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p false 2 3 := fun t => c5792 h t h2 h1 h16
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c279 h _x27 h7 h2 h1 t h12
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c496 h h4 h10 h20 _x13 _x9 t
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : ¬ p true 3 6 := fun t => c15803 h _x25 t h18 h6 _x9 _x13 h7 _x27 _x7
  have h24 : p true 4 6 := Classical.byContradiction (fun t => c15814 h t h22 _x25 h12 h18 h6 h7 _x27 _x7)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  exact c10614 h _x7 h24 _x1 h17 _x9 h25 h0 h20 _x13 h4 h2
theorem c15821 (_x9 : p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 0 3 := fun t => c15776 h t _x9 _x13 _x1 _x27 _x7
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p false 3 5 := fun t => c15819 h t _x9 _x13 _x1 _x27 _x7
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h8 t h2)
  have h11 : ¬ p false 2 6 := fun t => c492 h h10 h4 h1 _x9 _x13 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c273 h h7 h0 h5 h12 t h9
  have h14 : ¬ p true 2 5 := fun t => c279 h _x27 h0 h2 h9 t h12
  have h15 : ¬ p true 1 5 := fun t => c363 h _x27 h7 h9 t h5 h12
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h18 : ¬ p false 0 2 := fun t => c442 h h10 t _x13 _x9 h1 h16
  have h19 : ¬ p false 1 6 := fun t => c496 h h10 h4 h17 _x13 _x9 t
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : ¬ p false 2 3 := fun t => c5792 h t h2 h9 h20
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c15820 h t _x9 _x13 _x1 _x27 _x7)
  have h25 : ¬ p true 1 4 := fun t => c253 h _x27 h24 t h2 h23 h12
  have h26 : ¬ p true 3 4 := fun t => c259 h _x27 h24 t h2 h5 h12
  have h27 : ¬ p true 4 6 := fun t => c157 h h24 h0 h2 h23 h12 t
  have h28 : ¬ p true 2 4 := fun t => c257 h _x27 h24 t h23 h2 h21
  exact c1790 h h25 h28 h26 h27 h3 h15 h14 h13
theorem c15822 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x8 : ¬ p false 1 3) (_x12 : p false 2 3) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 _x9 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h7 : ¬ p false 2 6 := fun t => c726 h h4 h5 h6 t _x12 h2
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 3 4 := fun t => c243 h _x27 _x24 t h9 h1 h8
  have h12 : ¬ p true 2 4 := fun t => c231 h _x27 _x24 h0 h9 t h8
  have h13 : ¬ p true 2 5 := fun t => c347 h _x27 _x24 h0 h1 t _x42
  have h14 : ¬ p true 3 5 := fun t => c273 h _x24 h10 h1 h8 _x42 t
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c1796 h _x25 h12 h11 _x41 h3 t h13 h14)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h17 : ¬ p true 0 2 := fun t => c345 h _x24 t h8 _x42 h15 h0
  have h18 : ¬ p false 3 6 := fun t => c728 h h4 h5 h6 t _x12 h16
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c1385 h _x1 _x7 _x8 _x9 _x6 h7 h18 t)
  exact c628 h h5 h19 _x12 h2 h20 h6
theorem c15823 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 h2 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : ¬ p false 2 6 := fun t => c726 h h5 h6 h7 t h8 h3
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : ¬ p false 0 6 := fun t => c734 h t h5 h3 h8 _x13 h7
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h13 : ¬ p false 1 3 := fun t => c136 h h5 h6 _x13 h8 t h12
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : ¬ p true 0 3 := fun t => c15822 h t _x42 h11 h13 h8 _x41 _x25 h2 _x1 _x27 _x7
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c672 h h5 h17 h8 _x13 h7 t
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c1385 h _x1 _x7 h13 h2 h11 h9 t h18)
  have h20 : ¬ p false 2 5 := fun t => c702 h h5 h17 h19 h7 _x13 t
  have h21 : ¬ p false 0 2 := fun t => c642 h h5 t _x13 h7 h19 h3
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h20 t)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h24 : ¬ p true 3 5 := fun t => c279 h _x27 h15 h0 t h22 h10
  have h25 : ¬ p true 2 4 := fun t => c395 h _x27 h15 h14 t h22 _x42
  have h26 : ¬ p true 4 5 := fun t => c399 h _x27 h15 h14 t h22 h10
  have h27 : ¬ p true 3 6 := fun t => c285 h h23 h15 h0 t _x42 h22
  exact c1643 h h16 _x33 h24 h27 _x25 h25 h26 _x41
theorem c15824 (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 h2 h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : ¬ p true 5 6 := fun t => c15823 h t _x33 _x41 _x25 _x13 _x1 _x27 _x7
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c672 h h8 t h9 _x13 h0 h11
  have h13 : ¬ p false 3 6 := fun t => c708 h h8 h1 _x13 h9 t h11
  have h14 : ¬ p false 0 2 := fun t => c628 h h1 t h9 h5 h11 h0
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  exact c15784 h h16 h17 h1 h9 h5 h15 h6 _x27 _x7
theorem c15825 (_x37 : p true 3 4) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x14 : p false 2 5) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 h4 h1 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c692 h _x4 t h3 _x14 h8 _x20
  have h10 : ¬ p false 2 3 := fun t => c726 h h6 _x4 _x20 h8 t h3
  have h11 : ¬ p false 3 6 := fun t => c712 h h6 _x4 _x13 h8 t h3
  have h12 : ¬ p false 0 2 := fun t => c11573 h h8 _x4 h10 _x20 h2 _x1 h9 t _x7 _x19 h3 h6
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  exact c195 h _x27 h14 h1 h4 _x37 h13
theorem c15826 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c15824 h t _x41 _x25 _x13 _x1 _x27 _x7)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 5 := fun t => c275 h _x27 h2 h0 h1 t _x42
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 3 5 := fun t => c263 h _x27 h2 h5 h1 t _x42
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h12 : ¬ p true 4 5 := fun t => c551 h _x27 _x24 h0 h10 t _x42
  have h13 : ¬ p true 1 5 := fun t => c355 h _x27 _x24 h1 h5 t _x42
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h15 : ¬ p true 3 4 := fun t => c15825 h t h14 _x24 h4 h7 h8 _x13 _x1 _x27 _x7
  have h16 : ¬ p true 3 6 := fun t => c15790 h h15 h3 h6 h13 _x41 _x25 t h1 h2 _x27 h11
  have h17 : ¬ p true 1 6 := fun t => c15808 h h15 h3 h6 h13 _x41 t _x25 h1 _x24 _x27 h11
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c1796 h _x25 t h15 _x41 h11 h13 h3 h6)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c1897 h h11 h13 h6 h12 h17 t h16 _x41)
  exact c231 h _x27 _x24 h0 h10 h18 h19
theorem c15827 (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c15824 h t _x41 _x25 _x13 _x1 _x27 _x7)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h4 h3 h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p true 2 5 := fun t => c275 h _x27 h8 h3 h0 t _x42
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h14 : ¬ p true 0 3 := fun t => c15826 h t _x42 _x41 _x25 _x13 _x1 _x27 _x7
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c112 h h2 h15 t h9 h13 _x13
  have h17 : ¬ p false 0 6 := fun t => c690 h t h15 h6 h13 _x13 h1
  have h18 : ¬ p false 2 6 := fun t => c692 h h2 h15 h6 h13 t h1
  have h19 : ¬ p false 3 6 := fun t => c702 h h11 h15 t h1 _x13 h13
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c1385 h _x1 _x7 h16 h5 h17 h18 h19 t)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h23 : ¬ p false 0 2 := fun t => c644 h h15 t _x13 h1 h20 h6
  have h24 : ¬ p true 2 4 := fun t => c167 h _x27 h8 h7 t h0 h22
  have h25 : ¬ p true 0 2 := fun t => c15768 h _x42 _x25 h21 h24 _x41 h22 h12 t h0 h8 _x27 _x7
  exact c2 h h23 h25
theorem c15828 (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : ¬ p true 2 6 := fun t => c15811 h _x34 _x37 _x42 _x41 _x25 t _x24 _x22 _x27 _x7
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c712 h h4 h1 _x13 h7 t _x17
  have h9 : ¬ p false 0 2 := fun t => c662 h h4 t h7 h0 h5 _x17
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  exact c15795 h _x34 h11 _x37 _x42 _x41 _x25 h10 _x33 _x22 _x27 _x7
theorem c15829 (_x37 : p true 3 4) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x4 : p false 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 _x37 h4 h1 t
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c726 h h6 _x4 _x20 h8 t h3
  have h10 : ¬ p false 3 6 := fun t => c712 h h6 _x4 _x13 h8 t h3
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c10898 h _x4 h2 _x21 _x7 t h3 _x1 h9 h8 _x13 h6)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : ¬ p true 0 2 := fun t => c195 h _x27 t h1 h4 _x37 h12
  have h14 : ¬ p false 0 2 := fun t => c662 h h6 t h8 _x20 h11 h3
  exact c2 h h14 h13
theorem c15830 (_x24 : p true 0 3) (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c15827 h t _x41 _x25 _x13 _x1 _x27 _x7
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c15824 h t _x41 _x25 _x13 _x1 _x27 _x7)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h6 h5 h7 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p true 3 4 := fun t => c15829 h t _x24 h1 h3 h4 _x13 _x1 _x27 _x7
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c15828 h h14 t _x24 h0 h2 _x41 _x25 h8 _x13 h10 _x27 _x7)
  have h16 : ¬ p true 1 6 := fun t => c239 h _x27 _x24 h2 h15 h9 t
  have h17 : ¬ p true 2 6 := fun t => c231 h _x27 _x24 h5 h9 h15 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  exact c480 h h13 h4 _x13 h19 h18 h11
theorem c15831 (_x41 : ¬ p true 4 6) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 h1 h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c15824 h t _x41 _x25 _x13 _x1 _x27 _x7)
  have h12 : ¬ p true 5 6 := fun t => c15827 h t _x41 _x25 _x13 _x1 _x27 _x7
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p true 0 3 := fun t => c15830 h t _x41 _x25 _x13 _x1 _x27 _x7
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 1 6 := fun t => c572 h h0 h15 h4 h7 t h10
  have h17 : ¬ p false 2 6 := fun t => c696 h h0 h15 h4 h13 t _x13
  have h18 : ¬ p false 1 3 := fun t => c556 h h0 h15 t h7 h13 h10
  have h19 : ¬ p false 2 3 := fun t => c672 h h9 h15 t _x13 h10 h13
  have h20 : ¬ p false 0 2 := fun t => c644 h h15 t _x13 h10 h13 h4
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c1179 h _x1 h18 h3 h16 h20 h19 t h17)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h24 : ¬ p false 3 6 := fun t => c704 h h0 h15 t h13 h21 _x13
  have h25 : ¬ p true 3 4 := fun t => c171 h _x27 h6 h5 t h11 h22
  have h26 : p true 3 6 := Classical.byContradiction (fun t => c18 h h24 t)
  have h27 : ¬ p true 2 4 := fun t => c167 h _x27 h6 h5 t h11 h26
  exact c15795 h h27 h23 h25 h12 _x41 _x25 h26 h11 h6 _x27 _x7
theorem c15832 (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c136 h h3 _x4 _x13 _x12 t h0
  have h5 : ¬ p false 5 6 := fun t => c708 h h3 _x4 _x13 _x12 _x18 t
  have h6 : ¬ p false 4 6 := fun t => c728 h h3 _x4 t _x18 _x12 _x14
  exact c1384 h _x1 _x7 h4 _x9 _x6 _x15 h6 h5
theorem c15833 (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c136 h h3 _x4 _x13 _x12 t h0
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h5 h1 _x9 t)
  have h7 : ¬ p false 3 6 := fun t => c15832 h t _x15 _x6 _x14 _x12 _x4 _x9 _x13 _x1 _x7
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c1385 h _x1 _x7 h4 _x9 _x6 _x15 h7 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c1386 h _x1 _x7 h4 _x9 _x6 _x15 h7 t)
  exact c628 h _x4 _x2 _x12 h6 h8 h9
theorem c15834 (_x36 : p true 2 6) (_x16 : p false 3 4) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x41 : p true 4 6) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c136 h h3 _x4 _x13 _x12 t h0
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h5 h1 _x9 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p false 0 6 := fun t => c11074 h _x14 _x4 _x36 h5 h1 _x1 _x12 h6 _x9 _x13 t
  have h9 : ¬ p true 0 2 := fun t => c225 h _x24 t _x36 _x41 h7 h1
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15833 h t h10 h8 _x14 _x12 _x4 _x9 _x13 _x1 _x7)
  have h12 : ¬ p false 4 6 := fun t => c726 h h3 _x4 t h11 _x12 h6
  have h13 : ¬ p false 3 6 := fun t => c712 h h3 _x4 _x13 h11 t h6
  have h14 : ¬ p false 5 6 := fun t => c716 h h3 _x4 _x16 _x12 h11 t
  exact c1383 h _x1 _x7 h4 _x9 h8 h13 h12 h14
theorem c15835 (_x16 : p false 3 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x41 : p true 4 6) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c136 h h3 _x4 _x13 _x12 t h0
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h5 h1 _x9 t)
  have h7 : ¬ p true 2 6 := fun t => c15834 h t _x16 _x14 _x24 _x12 _x41 _x4 _x9 _x13 _x1 _x7
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c726 h h3 _x4 t h8 _x12 h6
  have h10 : ¬ p false 3 6 := fun t => c712 h h3 _x4 _x13 h8 t h6
  have h11 : ¬ p false 0 6 := fun t => c724 h t _x4 _x19 h6 _x12 h8
  have h12 : ¬ p false 5 6 := fun t => c716 h h3 _x4 _x16 _x12 h8 t
  exact c1383 h _x1 _x7 h4 _x9 h11 h10 h9 h12
theorem c15836 (_x24 : p true 0 3) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c15831 h t _x25 _x13 _x1 _x27 _x7)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 2 5 := fun t => c347 h _x27 _x24 h6 h8 t _x42
  have h10 : ¬ p true 3 5 := fun t => c525 h _x24 h5 h4 h1 _x42 t
  have h11 : ¬ p true 4 5 := fun t => c551 h _x27 _x24 h6 h4 t _x42
  have h12 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h6 h8 t h1
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h15 : ¬ p false 3 4 := fun t => c15835 h t h14 h13 _x24 h0 h1 h2 h3 _x13 _x1 _x7
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c537 h _x24 h5 t _x42 h1 h16
  have h18 : ¬ p true 0 2 := fun t => c191 h _x27 t h8 h6 h16 h1
  have h19 : ¬ p true 2 6 := fun t => c243 h _x27 _x24 h16 h4 h8 t
  exact c1546 h h18 _x33 h12 h19 h7 h17 h10 h11
theorem c15837 (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c136 h h3 _x4 _x13 _x12 t h0
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h5 h1 _x9 t)
  have h7 : ¬ p false 0 6 := fun t => c738 h t h3 _x19 _x13 _x12 _x18
  have h8 : ¬ p false 5 6 := fun t => c708 h h3 _x4 _x13 _x12 _x18 t
  have h9 : ¬ p false 4 6 := fun t => c642 h h3 _x2 _x13 t _x18 h6
  exact c1384 h _x1 _x7 h4 _x9 h7 _x15 h9 h8
theorem c15838 (_x20 : p false 4 6) (_x18 : ¬ p false 3 6) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c136 h h3 _x4 _x13 _x12 t h0
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h5 h1 _x9 t)
  have h7 : ¬ p false 0 6 := fun t => c734 h t h3 h6 _x12 _x13 _x20
  have h8 : ¬ p false 5 6 := fun t => c628 h _x4 _x2 _x12 h6 t _x20
  exact c1385 h _x1 _x7 h4 _x9 h7 _x15 _x18 h8
theorem c15839 (_x15 : ¬ p false 2 6) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c136 h h3 _x4 _x13 _x12 t h0
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h5 h1 _x9 t)
  have h7 : ¬ p false 3 6 := fun t => c15837 h t _x15 _x19 _x2 _x12 _x4 _x9 _x13 _x1 _x7
  have h8 : ¬ p false 4 6 := fun t => c15838 h t h7 _x15 _x2 _x12 _x4 _x9 _x13 _x1 _x7
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c1386 h _x1 _x7 h4 _x9 t _x15 h7 h8)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c1382 h _x1 _x7 h4 _x9 _x15 h7 h8 t)
  exact c634 h h9 _x2 _x13 _x16 h6 h10
theorem c15840 (_x15 : p false 2 6) (_x16 : p false 3 4) (_x36 : p true 2 6) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c136 h h3 _x4 _x13 _x12 t h0
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h5 h1 _x9 t)
  have h7 : ¬ p false 0 6 := fun t => c10840 h _x15 _x4 _x36 h5 _x12 h6 _x13 t h1
  have h8 : ¬ p false 4 6 := fun t => c726 h h3 _x4 t _x15 _x12 h6
  have h9 : ¬ p false 3 6 := fun t => c712 h h3 _x4 _x13 _x15 t h6
  have h10 : ¬ p false 5 6 := fun t => c716 h h3 _x4 _x16 _x12 _x15 t
  exact c1383 h _x1 _x7 h4 _x9 h7 h9 h8 h10
theorem c15841 (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 2 6 := fun t => c15840 h t h3 _x36 h2 h1 h0 _x13 _x1 _x7
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c15831 h t _x25 _x13 _x1 _x27 _x7)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 0 2 := fun t => c405 h t h7 h6 h5 _x42 _x35
  have h11 : ¬ p true 3 5 := fun t => c813 h h6 h8 t _x35 _x36 h5
  have h12 : ¬ p true 4 5 := fun t => c13172 h _x27 h11 _x25 _x33 _x37 t h10 h5 h8 h9 _x35
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  exact c15839 h h4 h14 h13 h3 h2 h1 h0 _x13 _x1 _x7
theorem c15842 (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c15836 h t _x42 _x33 _x25 _x13 _x1 _x27 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : ¬ p false 1 3 := fun t => c136 h h5 h6 _x13 h7 t h2
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h9 h3 h10 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : ¬ p false 2 6 := fun t => c15840 h t h12 _x36 h7 h6 h10 _x13 _x1 _x7
  have h14 : ¬ p true 2 5 := fun t => c15841 h t _x37 _x36 _x42 _x33 _x25 _x13 _x1 _x27 _x7
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c11074 h h15 h6 _x36 h9 h3 _x1 h7 h11 h10 _x13 t
  have h17 : ¬ p false 3 6 := fun t => c15832 h t h13 h16 h15 h7 h6 h10 _x13 _x1 _x7
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1385 h _x1 _x7 h8 h10 h16 h13 h17 t)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c1386 h _x1 _x7 h8 h10 h16 h13 h17 t)
  exact c672 h h5 h1 h7 _x13 h19 h18
theorem c15843 (_x36 : p true 2 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c15836 h t _x42 _x33 _x25 _x13 _x1 _x27 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : ¬ p false 1 3 := fun t => c136 h h5 h6 _x13 h7 t h2
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c15831 h t _x25 _x13 _x1 _x27 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h10 h3 h11 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c15842 h t _x36 _x42 _x33 _x25 _x13 _x1 _x27 _x7)
  have h14 : ¬ p true 0 2 := fun t => c191 h _x27 t h10 h3 h13 h9
  have h15 : ¬ p true 2 5 := fun t => c777 h h3 h10 t _x42 h9 h13
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : ¬ p false 0 6 := fun t => c11074 h h17 h6 _x36 h10 h3 _x1 h7 h12 h11 _x13 t
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15833 h t h16 h18 h17 h7 h6 h11 _x13 _x1 _x7)
  have h20 : ¬ p false 4 6 := fun t => c726 h h5 h6 t h19 h7 h12
  have h21 : ¬ p false 3 6 := fun t => c712 h h5 h6 _x13 h19 t h12
  have h22 : ¬ p false 5 6 := fun t => c696 h h6 h1 h12 t h19 _x13
  exact c1383 h _x1 _x7 h8 h11 h18 h21 h20 h22
theorem c15844 (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : ¬ p false 1 3 := fun t => c136 h h3 h4 _x13 h5 t h0
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h7 h1 h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 0 3 := fun t => c15836 h t _x42 _x33 _x25 _x13 _x1 _x27 _x7
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p true 2 6 := fun t => c15843 h t _x42 _x33 _x25 _x13 _x1 _x27 _x7
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c726 h h3 h4 t h14 h5 h9
  have h16 : ¬ p false 3 6 := fun t => c712 h h3 h4 _x13 h14 t h9
  have h17 : ¬ p false 5 6 := fun t => c696 h h4 h12 h9 t h14 _x13
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c1383 h _x1 _x7 h6 h8 t h16 h15 h17)
  have h19 : ¬ p false 3 4 := fun t => c736 h h18 h3 h9 t _x13 h14
  have h20 : ¬ p false 4 5 := fun t => c694 h h18 h12 h9 t _x13 h14
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  exact c503 h _x27 h10 h1 h21 h22 _x42
theorem c15845 (_x20 : p false 4 6) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x41 : p true 4 6) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x30 : p true 1 4) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c708 h h2 _x4 _x13 _x12 t _x21
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 0 2 := fun t => c628 h _x4 t _x12 _x17 _x21 _x20
  have h7 : ¬ p false 0 3 := fun t => c672 h h2 t _x12 _x13 _x20 _x21
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  exact c197 h h9 h8 h5 _x30 _x41 h4
theorem c15847 (_x38 : ¬ p true 3 5) (_x36 : ¬ p true 2 6) (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h0 h1 t _x41
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c1545 h _x23 _x33 h2 _x36 h3 t _x38 _x42)
  exact c15577 h _x24 _x42 _x36 _x33 _x38 _x23 _x27 _x41 h4 _x7
theorem c15848 (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c15831 h t _x25 _x13 _x1 _x27 _x7)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 h2 h4 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p false 1 3 := fun t => c136 h h10 h1 _x13 h11 t h8
  have h13 : ¬ p true 5 6 := fun t => c15844 h t _x33 _x25 _x13 _x1 _x27 _x7
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 0 6 := fun t => c706 h t h1 _x13 h11 h5 h14
  have h16 : ¬ p false 3 6 := fun t => c708 h h10 h1 _x13 h11 t h14
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p false 4 6 := fun t => c15845 h t h14 h11 h0 h1 h5 h6 _x13 _x7
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c1386 h _x1 _x7 h12 h4 h15 t h16 h18)
  have h20 : ¬ p false 0 3 := fun t => c696 h h1 t h5 h14 h19 _x13
  have h21 : ¬ p false 3 4 := fun t => c716 h h10 h1 t h11 h19 h14
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h24 : ¬ p true 2 4 := fun t => c227 h _x27 h22 h2 h3 t h0
  have h25 : ¬ p true 0 2 := fun t => c15784 h h17 t h1 h11 h5 h22 h7 _x27 _x7
  have h26 : ¬ p true 2 6 := fun t => c243 h _x27 h22 h23 h6 h3 t
  have h27 : p true 3 5 := Classical.byContradiction (fun t => c15847 h t h26 h25 h22 h13 _x33 h0 _x27 _x7)
  have h28 : ¬ p true 1 5 := fun t => c571 h _x27 h22 h27 t h6 h0
  have h29 : ¬ p true 4 5 := fun t => c519 h _x27 h7 h6 t h27 h17
  exact c1544 h h25 _x33 h24 h26 h9 h28 h29 h13
theorem c15849 (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 5 6 := fun t => c704 h _x4 _x3 _x18 t _x14 _x13
  have h4 : ¬ p false 4 6 := fun t => c702 h h2 _x3 _x18 t _x13 _x14
  exact c1384 h _x1 _x7 _x8 _x9 _x6 _x15 h4 h3
theorem c15850 (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x14 : p false 2 5) (_x8 : ¬ p false 1 3) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 _x9 t)
  have h3 : ¬ p false 3 6 := fun t => c15849 h t _x15 _x6 _x14 _x8 _x3 _x4 _x9 _x13 _x1 _x7
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c1386 h _x1 _x7 _x8 _x9 _x6 _x15 h3 t)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c1385 h _x1 _x7 _x8 _x9 _x6 _x15 h3 t)
  exact c644 h _x3 _x2 _x13 h4 h5 h2
theorem c15851 (_x14 : p false 2 5) (_x2 : p false 0 2) (_x16 : p false 3 4) (_x3 : p false 0 3) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p false 1 3 := fun t => c94 h h2 _x2 _x13 _x16 t h3
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h5 h0 _x9 t)
  have h7 : ¬ p false 0 6 := fun t => c10762 h _x16 h5 _x2 _x3 _x4 _x9 _x1 _x33 h6 _x14 _x13 t h2
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15850 h t h7 _x14 h4 _x2 _x3 _x4 _x9 _x13 _x1 _x7)
  have h9 : ¬ p false 3 6 := fun t => c712 h h2 _x4 _x13 h8 t h6
  have h10 : ¬ p false 5 6 := fun t => c696 h _x4 _x3 h6 t h8 _x13
  have h11 : ¬ p false 4 6 := fun t => c662 h h2 _x2 h8 t _x16 h6
  exact c1383 h _x1 _x7 h4 _x9 h7 h9 h11 h10
theorem c15852 (_x25 : ¬ p true 0 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 h2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c15831 h t _x25 _x13 _x1 _x27 _x7)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c15848 h t _x25 _x13 _x1 _x27 _x7)
  have h12 : ¬ p true 0 3 := fun t => c235 h _x27 t h11 h1 h4 h10
  have h13 : ¬ p true 3 4 := fun t => c143 h _x27 h5 h1 h11 t h10
  have h14 : ¬ p true 0 2 := fun t => c203 h _x27 t h11 h0 h4 h10
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h18 : ¬ p false 1 3 := fun t => c94 h h8 h17 _x13 h16 t h6
  have h19 : ¬ p false 2 5 := fun t => c15851 h t h17 h16 h15 h11 h9 h2 _x13 _x1 _x7
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : ¬ p true 4 5 := fun t => c15503 h h19 h10 t h5 _x7
  have h22 : ¬ p true 5 6 := fun t => c275 h _x27 h5 h0 h11 h20 t
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  have h25 : ¬ p false 2 6 := fun t => c668 h h15 h17 t h24 h23 h16
  have h26 : ¬ p false 3 6 := fun t => c636 h h8 h17 _x13 h16 t h24
  have h27 : ¬ p false 0 6 := fun t => c634 h t h17 _x13 h16 h3 h24
  have h28 : ¬ p false 4 6 := fun t => c644 h h15 h17 _x13 t h24 h3
  exact c1386 h _x1 _x7 h18 h2 h27 h25 h26 h28
theorem c15853 (_x4 : p false 0 4) (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x25 : p true 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 h1 _x9 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c734 h t h5 h3 _x12 _x13 _x20
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p false 0 2 := fun t => c15833 h _x15 t h6 _x14 _x12 _x4 _x9 _x13 _x1 _x7
  have h9 : ¬ p false 3 6 := fun t => c728 h h5 _x4 _x20 t _x12 _x14
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  exact c223 h _x25 h10 h0 h11 h1 h7
theorem c15854 (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x11 : ¬ p false 1 6) (_x6 : ¬ p false 0 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h1 h0 _x9 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c702 h h5 t _x18 _x20 _x13 _x14
  have h7 : ¬ p false 0 2 := fun t => c642 h h5 t _x13 _x20 _x18 h2
  have h8 : ¬ p false 1 3 := fun t => c822 h h3 t _x18 _x20 _x13 _x14
  exact c880 h h7 h6 _x4 _x6 _x7 h8 _x9 _x11
theorem c15855 (_x15 : ¬ p false 2 6) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 h1 h3 t)
  have h5 : ¬ p false 1 6 := fun t => c854 h t h0 h4 _x12 _x13 _x20
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c734 h t h7 h4 _x12 _x13 _x20
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c15852 h t _x13 _x1 _x27 _x7)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h12 : ¬ p true 3 4 := fun t => c259 h _x27 h9 t h1 h2 h11
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c15853 h t _x15 _x20 _x14 _x12 h9 h3 _x13 _x1 _x7
  have h15 : ¬ p false 3 6 := fun t => c15854 h t h14 h5 h8 _x20 _x14 h3 _x13 _x7
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c223 h h9 t h11 h16 h1 h10
  have h18 : ¬ p true 0 3 := fun t => c249 h h9 t h16 h11 h2 h10
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : ¬ p false 1 3 := fun t => c94 h h7 h19 _x13 h13 t h0
  have h22 : ¬ p false 5 6 := fun t => c644 h h20 h19 _x13 _x20 t h4
  exact c1385 h _x1 _x7 h21 h3 h8 _x15 h15 h22
theorem c15856 (_x20 : p false 4 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c15852 h t _x13 _x1 _x27 _x7)
  have h4 : ¬ p true 2 5 := fun t => c467 h _x27 h3 h1 h2 t _x42
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h7 : ¬ p true 3 5 := fun t => c587 h _x27 h3 h1 h6 t _x42
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 h6 h0 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t h6
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c734 h t h13 h9 h8 _x13 _x20
  have h15 : ¬ p false 1 6 := fun t => c854 h t h11 h9 h8 _x13 _x20
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15855 h t _x20 h5 h8 _x13 _x1 _x27 _x7)
  have h17 : ¬ p false 0 4 := fun t => c726 h h13 t _x20 h16 h8 h9
  have h18 : ¬ p false 3 6 := fun t => c15854 h t h17 h15 h14 _x20 h5 h0 _x13 _x7
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 2 4 := fun t => c255 h _x27 h3 t h2 h6 h19
  have h21 : ¬ p true 4 5 := fun t => c513 h h3 h10 h6 h19 _x42 t
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p false 0 3 := fun t => c678 h h13 t h8 h16 _x20 h22
  have h24 : ¬ p false 1 3 := fun t => c798 h h11 t h8 h16 _x20 h22
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c880 h t h23 h17 h14 _x7 h24 h0 h15)
  have h27 : ¬ p true 2 6 := fun t => c249 h h3 h25 h19 t h2 h1
  have h28 : ¬ p true 1 5 := fun t => c585 h h3 h25 h19 _x42 t h1
  have h29 : ¬ p false 3 4 := fun t => c662 h h13 h26 h16 _x20 t h9
  have h30 : p true 0 2 := Classical.byContradiction (fun t => c1546 h t _x33 h20 h27 h12 h28 h7 h21)
  have h31 : p true 3 4 := Classical.byContradiction (fun t => c16 h h29 t)
  exact c195 h _x27 h30 h2 h1 h31 h19
theorem c15858 (_x2 : p false 0 2) (_x6 : ¬ p false 0 6) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x10 : p false 1 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c6464 h _x10 _x13 t _x1 _x16 _x20 _x14 _x15 _x19 _x3 _x2 _x6)
  exact c640 h _x3 _x2 _x13 _x19 h0 _x18
theorem c15859 (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x35 : ¬ p true 2 5) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 3 6 := fun t => c223 h _x25 _x23 _x36 t _x29 _x30
  have h2 : ¬ p true 1 5 := fun t => c465 h _x25 _x23 _x36 _x42 t _x30
  exact c1696 h _x24 _x33 _x37 h1 h0 h2 _x35 _x40
theorem c15860 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c732 h t h3 _x14 _x13 _x16 _x18
  exact c15858 h _x2 h4 _x18 _x19 _x3 _x16 _x15 _x20 _x14 _x13 _x1 h0
theorem c15861 (_x15 : ¬ p false 2 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c15856 h t _x42 _x33 _x13 _x1 _x27 _x7
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : ¬ p false 1 4 := fun t => c15821 h t _x13 _x1 _x27 _x7
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c15852 h t _x13 _x1 _x27 _x7)
  have h6 : ¬ p true 2 5 := fun t => c467 h _x27 h5 h3 h4 t _x42
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t h10
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h14 : ¬ p true 3 4 := fun t => c259 h _x27 h5 t h10 h4 h13
  have h15 : ¬ p true 0 3 := fun t => c229 h h5 t h10 h4 h13 h1
  have h16 : ¬ p true 4 5 := fun t => c393 h h5 h8 h4 h13 _x42 t
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h20 : ¬ p true 0 2 := fun t => c15859 h t h16 h15 h14 h13 h6 _x42 _x33 h5 h3 h10
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h22 : ¬ p false 1 3 := fun t => c94 h h12 h21 _x13 h17 t h9
  have h23 : ¬ p false 3 6 := fun t => c15860 h t h21 h19 h18 h17 _x15 h0 h7 _x13 _x1 _x7
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c1386 h _x1 _x7 h22 h2 t _x15 h23 h0)
  have h25 : p false 5 6 := Classical.byContradiction (fun t => c1382 h _x1 _x7 h22 h2 _x15 h23 h0 t)
  exact c682 h h24 h18 h17 _x13 h7 h25
theorem c15862 (_x24 : p true 0 3) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t h0
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h3 h0 _x9 t)
  have h5 : ¬ p false 0 4 := fun t => c712 h h2 t _x13 _x15 _x18 h4
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 3 5 := fun t => c587 h _x27 _x25 h6 h0 t _x42
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h10 : ¬ p true 4 5 := fun t => c551 h _x27 _x24 h0 h6 t _x42
  have h11 : ¬ p true 2 4 := fun t => c227 h _x27 _x24 h0 h3 t _x41
  have h12 : ¬ p true 1 5 := fun t => c557 h _x25 _x24 h0 t _x42 _x41
  have h13 : ¬ p true 2 6 := fun t => c229 h _x25 _x24 h0 h3 t _x41
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c1546 h t _x33 h11 h13 h1 h12 h7 h10)
  have h16 : ¬ p false 0 3 := fun t => c698 h h2 t _x18 _x15 _x13 h14
  have h17 : ¬ p false 1 3 := fun t => c818 h h9 t _x18 _x15 _x13 h14
  have h18 : ¬ p false 0 6 := fun t => c738 h t h2 h14 _x13 h8 _x18
  have h19 : ¬ p false 1 6 := fun t => c858 h t h9 h14 _x13 h8 _x18
  have h20 : ¬ p true 3 4 := fun t => c191 h _x27 h15 h3 h0 t _x41
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c880 h t h16 h5 h18 _x7 h17 _x9 h19)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  exact c658 h h2 h21 _x15 _x18 h22 h14
theorem c15863 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x27 : p true 0 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c15757 h t _x7)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c15484 h t _x7)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 3 := fun t => c15862 h t _x18 _x15 _x41 _x42 _x33 _x25 _x9 _x13 _x27 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c698 h h5 h8 _x18 _x15 _x13 t
  have h10 : ¬ p false 1 6 := fun t => c360 h h5 h8 h0 _x15 t h2
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : ¬ p true 0 2 := fun t => c441 h _x25 t h6 h12 _x42 h11
  have h14 : ¬ p true 3 6 := fun t => c513 h _x25 _x22 h3 t _x42 h11
  exact c9944 h _x27 h13 h6 _x42 _x25 h1 _x22 h14 h11 h3
end A5.SevenCert
