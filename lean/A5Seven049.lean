import A5Seven048
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c10744 (_x23 : p true 0 2) (_x28 : p true 1 2) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 1 6 := fun t => c189 h _x23 _x22 t _x41 _x37 _x33
  have h2 : ¬ p true 1 5 := fun t => c10742 h t h1 _x23 _x25 _x39 _x37 _x36 _x30 _x22 _x33 _x27 h0
  have h3 : ¬ p true 3 5 := fun t => c10740 h t h2 _x28 _x23 _x25 _x37 _x36 _x41 _x30 _x22 _x33 _x29
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c1901 h h0 h2 h3 t _x27 h1 _x36 _x39)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c1911 h h0 h2 t h3 _x27 h1 _x36 _x39)
  exact c37 h _x25 _x22 _x29 _x33 h5 h4
theorem c10745 (_x31 : ¬ p true 1 5) (_x35 : ¬ p true 2 5) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x39 : ¬ p true 3 6) (_x16 : ¬ p false 3 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 3 5 := fun t => c25 h h1 h0 _x28 _x33 t h2
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c1911 h _x26 _x31 _x35 h3 _x27 t _x36 _x39)
  have h8 : ¬ p false 1 3 := fun t => c330 h h5 _x2 _x14 h6 t h4
  have h9 : ¬ p false 1 2 := fun t => c314 h h5 _x2 t h6 _x17 h4
  have h10 : ¬ p true 0 3 := fun t => c237 h h1 t _x33 _x28 h7 _x41
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c1278 h _x1 h9 h8 t _x4 _x16 _x19 _x20)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  exact c332 h h12 _x2 _x14 h6 h11 h4
theorem c10746 (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 _x14 _x10 t _x18
  have h1 : ¬ p false 1 6 := fun t => c340 h _x3 _x2 _x15 t _x10 _x17
  exact c1278 h _x1 _x7 h0 h1 _x4 _x16 _x19 _x20
theorem c10747 (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x6 : p false 0 6) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c10746 h t _x7 _x3 _x19 _x2 _x20 _x4 _x18 _x16 _x15 _x1 _x17 _x14 _x6
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1283 h _x1 _x7 t h0 _x4 _x16 _x19 _x20)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1273 h _x1 _x7 h0 t _x4 _x16 _x19 _x20)
  exact c334 h _x6 _x2 _x14 _x17 h1 h2
theorem c10748 (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x1 : ¬ p false 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 4 6 := fun t => c10743 h t _x39 _x36 _x41 _x30 h0 _x33 _x34 _x27 _x29
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 0 4 := fun t => c710 h h5 t h3 h4 h2 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : ¬ p false 3 4 := fun t => c736 h h5 h10 h2 t h3 h11
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c10744 h t _x28 h8 _x39 h13 _x36 _x41 _x30 h0 _x33 _x27 _x29
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c638 h h5 h15 h3 t h2 h6
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c37 h h8 h0 _x29 _x33 t h17
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10745 h t h18 h16 h15 _x28 h1 h7 _x39 h12 _x36 _x41 _x1 _x33 h2 h4 _x27 h9)
  have h20 : ¬ p true 0 3 := fun t => c117 h h8 t _x33 _x28 h19 h17
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : p false 1 2 := Classical.byContradiction (fun t => c10747 h t h21 h5 h16 h15 h1 h7 h6 h12 h11 _x1 h2 h4)
  have h23 : ¬ p false 1 5 := fun t => c314 h h5 h15 h22 t h2 h6
  have h24 : ¬ p false 1 3 := fun t => c378 h h5 h10 h2 t h22 h11
  have h25 : ¬ p false 1 6 := fun t => c364 h h5 h21 h2 h4 h22 t
  exact c1268 h _x1 h24 h23 h25 h7 h12 h16 h1
theorem c10749 (_x23 : p true 0 2) (_x7 : p false 1 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x9 : ¬ p false 1 4) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p false 4 6 := fun t => c10743 h t _x39 _x36 _x41 h0 _x22 _x33 _x34 _x27 _x29
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 0 4 := fun t => c710 h h5 t h3 h4 h2 h6
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : ¬ p false 3 4 := fun t => c736 h h5 h10 h2 t h3 h11
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c189 h _x23 _x22 t _x41 h13 _x33
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p true 1 5 := fun t => c10742 h t h14 _x23 h8 _x39 h13 _x36 h0 _x22 _x33 _x27 h9
  have h17 : ¬ p false 0 2 := fun t => c318 h h10 t _x7 h15 h6 h2
  have h18 : ¬ p false 0 3 := fun t => c364 h h5 t h2 h4 _x7 h15
  have h19 : ¬ p false 4 5 := fun t => c500 h h5 h10 t h3 _x7 h15
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c6936 h h16 _x27 _x7 h17 _x9 h1 h18 _x29 h19 t h14)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  exact c55 h h20 _x22 h0 h22 h21 _x33
theorem c10750 (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h4 t h0 h5
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : ¬ p false 0 4 := fun t => c710 h h3 t h0 h9 h4 h10
  have h12 : ¬ p false 4 6 := fun t => c10743 h t _x39 _x36 _x41 h7 h8 _x33 _x34 _x27 _x29
  have h13 : ¬ p true 1 2 := fun t => c10748 h t _x39 _x36 _x41 h7 _x1 _x33 _x34 _x27 _x29
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c378 h h3 h2 h4 t h14 h5
  have h16 : ¬ p true 0 2 := fun t => c10749 h t h14 _x39 _x36 _x41 _x9 h8 _x33 _x34 _x27 _x29
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c638 h h3 h17 h0 t h4 h10
  have h19 : ¬ p false 1 5 := fun t => c314 h h3 h17 h14 t h4 h10
  have h20 : ¬ p false 1 6 := fun t => c318 h h2 h17 h14 t h10 h4
  exact c1268 h _x1 h15 h19 h20 h11 h6 h18 h12
theorem c10751 (_x20 : p false 4 6) (_x4 : p false 0 4) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 _x13 _x14 _x17 t
  have h1 : ¬ p false 0 3 := fun t => c690 h _x6 t _x17 _x14 _x13 _x20
  exact c10728 h _x4 h0 _x5 _x16 h1 _x20 _x9 _x1 _x12 _x14 _x13 _x6
theorem c10752 (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c478 h _x6 _x4 _x13 _x14 _x10 t
  have h1 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 _x13 _x14 _x17 t
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 4 5 := fun t => c8493 h _x15 _x3 t _x17 _x6 _x4 _x14 _x13 _x10
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c1230 h _x1 t _x9 h0 _x3 _x12 _x16 h1)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h7 : ¬ p false 5 6 := fun t => c474 h _x6 _x4 _x13 h5 _x10 t
  have h8 : ¬ p true 5 6 := fun t => c753 h h2 _x28 h3 _x39 t h6
  exact c21 h h7 h8
theorem c10753 (_x3 : p false 0 3) (_x4 : p false 0 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c694 h _x6 _x3 _x17 t _x13 _x15
  have h1 : ¬ p false 5 6 := fun t => c696 h _x4 _x3 _x17 t _x15 _x13
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c753 h _x30 _x28 _x33 _x39 h3 h2
theorem c10754 (_x28 : p true 1 2) (_x39 : p true 3 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 4 := fun t => c145 h t h1 _x28 h2 _x39 _x41
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c710 h _x6 h4 _x13 _x14 _x17 t
  have h6 : ¬ p false 0 3 := fun t => c10753 h t h4 _x28 _x39 _x15 h0 h2 _x17 _x13 _x6
  have h7 : ¬ p false 1 5 := fun t => c10752 h h6 t h4 _x28 _x39 _x16 _x15 _x9 _x1 _x12 _x17 _x14 _x13 _x6
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c1235 h _x1 t _x9 h7 h6 _x12 _x16 h5)
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c1220 h _x1 _x9 h7 t h6 _x12 _x16 h5)
  have h11 : ¬ p true 4 5 := fun t => c751 h h8 _x28 h2 _x39 _x41 t
  have h12 : ¬ p false 4 5 := fun t => c484 h _x6 h4 t _x14 h9 h10
  exact c19 h h12 h11
theorem c10755 (_x18 : p false 3 6) (_x8 : ¬ p false 1 3) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c710 h _x6 t _x13 _x14 _x17 _x18
  have h1 : ¬ p false 4 5 := fun t => c638 h _x6 _x2 _x13 t _x17 _x18
  have h2 : ¬ p false 4 6 := fun t => c642 h _x5 _x2 _x13 t _x18 _x17
  have h3 : ¬ p false 1 5 := fun t => c314 h _x6 _x2 _x7 t _x17 _x18
  have h4 : ¬ p false 1 6 := fun t => c318 h _x5 _x2 _x7 t _x18 _x17
  exact c1268 h _x1 _x8 h3 h4 h0 _x16 h1 h2
theorem c10756 (_x10 : p false 1 5) (_x4 : p false 0 4) (_x7 : p false 1 2) (_x39 : p true 3 6) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c474 h _x6 _x4 _x13 _x7 _x10 t
  have h1 : ¬ p false 0 3 := fun t => c362 h _x6 t _x17 _x10 _x7 _x15
  have h2 : ¬ p false 4 5 := fun t => c482 h _x6 _x4 t _x10 _x7 _x15
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  exact c521 h h4 _x22 _x30 h5 h3 _x39
theorem c10757 (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 3 4 := fun t => c736 h h1 h0 _x17 t h2 h3
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 0 2 := fun t => c177 h t h7 h5 _x41 _x39 h6
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 1 2 := fun t => c10754 h t _x39 h4 h3 _x41 _x9 _x1 _x12 _x17 _x14 h2 h1
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : ¬ p false 1 3 := fun t => c378 h h1 h0 _x17 t h11 h3
  have h13 : ¬ p false 3 6 := fun t => c10755 h t h12 h11 h9 h4 _x1 _x17 _x14 h2 h1 h0
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h15 : ¬ p false 1 5 := fun t => c10756 h t h14 h11 _x39 h3 h5 h7 _x17 h2 h1
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 2 5 := fun t => c849 h h16 h5 _x41 _x39 h6 t
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c938 h t _x25 _x26 _x27 h10 _x34 h17 _x36)
  have h19 : ¬ p true 4 5 := fun t => c533 h h18 h7 h16 t _x41 _x39
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p false 1 6 := fun t => c484 h h1 h14 h20 _x14 h11 t
  have h22 : ¬ p false 0 3 := fun t => c694 h h1 t _x17 h20 h2 h3
  exact c1220 h _x1 _x9 h15 h21 h22 _x12 h4 h13
theorem c10758 (_x4 : p false 0 4) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 3 4 := fun t => c736 h _x6 h2 _x17 t h1 h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 1 5 := fun t => c10756 h t _x4 h0 _x39 h3 _x30 _x22 _x17 h1 _x6
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c529 h _x25 _x22 h7 t _x39 _x41
  have h9 : ¬ p true 5 6 := fun t => c535 h _x25 _x22 h7 t _x39 h5
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c1548 h _x23 _x28 _x34 _x36 _x26 h8 t h9)
  have h12 : ¬ p false 0 3 := fun t => c696 h _x4 t _x17 h10 h3 h1
  have h13 : ¬ p true 0 3 := fun t => c533 h t _x22 h7 h11 _x41 _x39
  exact c3 h h12 h13
theorem c10759 (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1551 h _x23 _x28 _x34 _x36 h1 _x31 t _x40)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c7997 h _x40 _x31 _x25 t _x36 _x22 _x23 h1 _x39 _x28 h0 _x6)
  exact c509 h _x25 _x22 _x29 h2 h3 _x41
theorem c10760 (_x31 : ¬ p true 1 5) (_x25 : p true 0 4) (_x18 : ¬ p false 3 6) (_x28 : ¬ p true 1 2) (_x39 : p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x9 : ¬ p false 1 4) (_x22 : p true 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 2 := fun t => c177 h t _x22 h1 _x41 _x39 h2
  have h4 : ¬ p false 0 4 := fun t => c10758 h t _x25 _x28 h3 _x39 _x36 _x41 h1 _x22 _x17 _x34 _x6 h0
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : ¬ p false 1 3 := fun t => c378 h _x6 h5 _x17 t h7 h6
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h11 : ¬ p false 4 6 := fun t => c490 h _x6 h5 h10 h7 h9 t
  have h12 : ¬ p false 0 3 := fun t => c362 h _x6 t _x17 h10 h7 h6
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c1629 h h12 h8 _x12 _x18 h4 _x9 t h11)
  have h14 : ¬ p false 1 6 := fun t => c500 h _x6 h5 h13 h9 h7 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c10759 h t _x31 _x25 _x28 h3 _x39 _x36 _x41 _x22 _x34 _x6 _x29)
  have h17 : ¬ p true 3 5 := fun t => c541 h _x25 _x22 h15 _x39 t h16
  have h18 : ¬ p true 5 6 := fun t => c513 h _x25 _x22 _x29 _x39 t h16
  exact c1550 h h3 _x28 _x34 _x36 h0 _x31 h17 h18
theorem c10761 (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c10739 h t _x1 _x12 _x34 _x27 _x29)
  have h1 : ¬ p false 1 4 := fun t => c10714 h t _x1 _x12 _x34 _x27 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : ¬ p false 3 4 := fun t => c736 h h8 h10 h5 t h7 h11
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c10750 h t _x36 h0 h1 _x1 h4 _x34 _x27 _x29)
  have h15 : ¬ p true 0 2 := fun t => c177 h t h3 h2 h0 h14 h4
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p true 1 2 := fun t => c10754 h t h14 h12 h11 h0 h1 _x1 _x12 h5 h6 h7 h8
  have h18 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h17)
  have h19 : ¬ p false 1 3 := fun t => c378 h h8 h10 h5 t h18 h11
  have h20 : ¬ p false 3 6 := fun t => c10755 h t h19 h18 h16 h12 _x1 h5 h6 h7 h8 h10
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c10757 h t h14 _x36 h0 h1 _x1 _x12 h5 h6 _x34 _x27 h9)
  have h22 : ¬ p false 0 4 := fun t => c10758 h t h21 h17 h15 h14 _x36 h0 h2 h3 h5 _x34 h8 h9
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10760 h t h21 h20 h17 h14 _x36 h0 h1 h3 _x12 h5 _x34 h8 _x29)
  have h24 : ¬ p true 3 5 := fun t => c529 h h21 h3 h23 t h14 h0
  have h25 : ¬ p true 5 6 := fun t => c535 h h21 h3 h23 t h14 h13
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h25)
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c1548 h h15 h17 _x34 _x36 h9 h24 t h25)
  have h28 : ¬ p true 0 3 := fun t => c533 h t h3 h23 h27 h0 h14
  have h29 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h28)
  have h30 : ¬ p false 4 6 := fun t => c690 h h8 h29 h5 h6 h7 t
  have h31 : ¬ p false 4 5 := fun t => c694 h h8 h29 h5 t h7 h11
  have h32 : ¬ p false 1 6 := fun t => c364 h h8 h29 h5 h6 h18 t
  have h33 : ¬ p false 1 5 := fun t => c362 h h8 h29 h5 t h18 h11
  exact c7816 h h33 _x1 h32 h6 h30 h22 h12 h31 h26 h29 h8
theorem c10762 (_x16 : p false 3 4) (_x28 : p true 1 2) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 _x13 _x14 _x17 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 2 6 := fun t => c10753 h _x3 _x4 _x28 h2 t h0 _x33 _x17 _x13 _x6
  have h4 : ¬ p false 4 6 := fun t => c690 h _x6 _x3 _x17 _x14 _x13 t
  have h5 : ¬ p false 5 6 := fun t => c634 h _x6 _x2 _x13 _x16 _x17 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c753 h h0 _x28 _x33 h2 h6 t
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c7890 h t h3 h8 h5 h1 _x16 h4 _x1 _x5 _x2 _x3 _x13 _x9
  have h10 : ¬ p false 1 2 := fun t => c8334 h t _x9 _x17 h3 h5 _x3 h1 _x16 h8 _x2 _x14 _x4
  exact c1372 h _x1 h10 _x9 h9 h3 h1 h4 h5
theorem c10763 (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 5 6 := fun t => c749 h _x30 _x28 _x33 _x38 t _x41
  have h1 : ¬ p true 2 5 := fun t => c767 h _x32 _x28 t _x38 _x37 _x41
  exact c1089 h _x23 _x24 _x25 _x27 _x31 h1 _x40 h0
theorem c10764 (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c10763 h t _x40 _x32 _x31 _x37 _x28 _x23 _x24 _x25 _x41 _x30 _x33 _x27
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4035 h _x33 _x30 _x29 _x37 _x39 h0 _x28 _x36 _x32 _x41 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c1091 h _x23 _x24 _x25 _x27 _x31 t h0 _x40)
  exact c797 h _x30 _x29 _x33 h2 h1 _x41
theorem c10765 (_x32 : p true 1 6) (_x31 : ¬ p true 1 5) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x23 : ¬ p true 0 2) (_x39 : p true 3 6) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c10764 h t _x32 _x31 _x37 _x28 _x23 _x39 _x24 _x25 _x36 _x41 _x30 _x33 _x27 _x29)
  have h1 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t h0 _x41 _x39
  have h2 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 h0 t
  have h3 : ¬ p true 5 6 := fun t => c801 h _x30 _x29 _x33 _x36 t h0
  exact c1090 h _x23 _x24 _x25 _x27 _x31 h1 h2 h3
theorem c10766 (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : ¬ p false 3 6 := fun t => c710 h h3 h4 h1 h2 h0 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : ¬ p false 1 6 := fun t => c478 h h3 h4 h1 h2 h7 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  exact c10765 h h9 _x31 _x29 _x37 _x28 _x23 h6 _x24 _x25 _x36 _x41 _x30 _x33 _x27
theorem c10767 (_x28 : p true 1 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 4 := fun t => c157 h t h1 _x29 _x33 _x36 _x41
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c710 h h5 h7 h3 h4 h2 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c177 h t h1 h0 _x41 h9 _x33
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p true 0 3 := fun t => c175 h t h1 h0 _x41 _x36 _x33
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c10762 h t _x28 h11 h13 h7 _x9 _x1 _x33 h2 h4 h3 h5 h15
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10766 h t h17 _x28 h10 h12 h6 _x36 _x41 h0 _x33 _x34 _x27 _x29)
  have h19 : ¬ p true 4 5 := fun t => c751 h h18 _x28 _x33 h9 _x41 t
  have h20 : ¬ p true 2 5 := fun t => c809 h h18 _x29 h17 _x41 _x36 t
  have h21 : ¬ p true 3 5 := fun t => c847 h h18 h0 _x41 _x36 _x33 t
  have h22 : ¬ p true 5 6 := fun t => c745 h h18 _x28 _x33 h17 _x41 t
  exact c1087 h h10 h12 h6 _x27 h20 h21 h19 h22
theorem c10768 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 1 4 := fun t => c10714 h t _x1 _x12 _x34 _x27 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c10739 h t _x1 _x12 _x34 _x27 _x29)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c10761 h t _x1 _x12 _x34 _x27 _x29)
  have h12 : ¬ p true 0 4 := fun t => c157 h t h7 _x29 h0 h11 h10
  have h13 : ¬ p true 0 3 := fun t => c175 h t h7 h9 h10 h11 h0
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : ¬ p false 3 6 := fun t => c710 h h4 h14 h3 h2 h1 t
  have h17 : ¬ p false 4 6 := fun t => c690 h h4 h15 h1 h2 h3 t
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : ¬ p true 0 2 := fun t => c177 h t h7 h9 h10 h18 h0
  have h20 : ¬ p true 1 2 := fun t => c10767 h t h11 h10 h8 _x1 h0 _x34 _x27 _x29
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h20)
  have h22 : ¬ p false 1 3 := fun t => c134 h h6 h14 h3 h21 t h1
  have h23 : ¬ p false 1 5 := fun t => c126 h h14 h15 h1 t h21 h3
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h25 : ¬ p true 4 5 := fun t => c799 h h24 _x29 h0 h11 h10 t
  have h26 : ¬ p true 3 5 := fun t => c847 h h24 h9 h10 h11 h0 t
  have h27 : ¬ p true 2 5 := fun t => c849 h h24 h9 h10 h18 h0 t
  have h28 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h25)
  have h29 : p true 5 6 := Classical.byContradiction (fun t => c1087 h h19 h13 h12 _x27 h27 h26 h25 t)
  have h30 : ¬ p false 2 6 := fun t => c694 h h4 h15 h1 h28 h3 t
  have h31 : ¬ p true 3 4 := fun t => c837 h h24 h9 t h0 h11 h29
  have h32 : p false 5 6 := Classical.byContradiction (fun t => c1367 h _x1 h22 h8 h23 h30 h16 h17 t)
  have h33 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h31)
  exact c682 h h4 h15 h33 h3 h2 h32
theorem c10769 (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h4 t h0 h5
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : ¬ p false 0 3 := fun t => c690 h h3 t h4 h8 h0 h9
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h13 : ¬ p false 1 5 := fun t => c406 h h3 h12 t h8 h0 h9
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h17 : ¬ p false 1 2 := fun t => c266 h h3 h12 t h8 h4 h16
  have h18 : ¬ p false 0 4 := fun t => c710 h h3 t h0 h8 h4 h16
  have h19 : ¬ p false 0 2 := fun t => c642 h h2 t h0 h9 h16 h4
  have h20 : p true 1 2 := Classical.byContradiction (fun t => c7 h h17 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h23 : ¬ p true 4 5 := fun t => c117 h h21 h11 h15 h20 h14 t
  have h24 : ¬ p true 2 5 := fun t => c99 h h21 h22 t h14 _x29 h7
  have h25 : ¬ p true 3 5 := fun t => c79 h h21 h22 h20 h14 t h7
  exact c1893 h h1 h24 h25 h23 _x27 _x36 _x39 _x41
theorem c10770 (_x28 : p true 1 2) (_x39 : p true 3 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p false 1 6 := fun t => c422 h _x5 _x1 t _x20 _x13 _x14
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c690 h _x6 t _x17 _x14 _x13 _x20
  have h4 : ¬ p false 1 5 := fun t => c406 h _x6 _x1 t _x14 _x13 _x20
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p false 3 6 := fun t => c10692 h t _x39 _x28 _x20 h2 _x17 _x14 _x13 _x6 _x5
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c1215 h t _x9 h4 h1 h3 _x12 _x16 h6)
  have h8 : ¬ p false 5 6 := fun t => c384 h _x5 _x1 h7 _x13 _x20 t
  have h9 : ¬ p false 4 5 := fun t => c386 h _x6 _x1 h7 _x14 t _x20
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  exact c753 h h0 _x28 h5 _x39 h10 h11
theorem c10771 (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : ¬ p false 0 3 := fun t => c690 h h2 t h0 h3 h1 h4
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h10 : ¬ p false 1 6 := fun t => c422 h h8 h9 t h4 h1 h3
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c406 h h2 h9 t h3 h1 h4
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p false 1 4 := fun t => c402 h h8 h9 t h4 h14 h3
  have h16 : ¬ p false 3 4 := fun t => c736 h h2 h8 h0 t h1 h14
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c10769 h t _x36 _x41 _x12 _x34 _x27 _x29)
  have h20 : ¬ p true 1 2 := fun t => c10770 h t h19 h16 h15 h4 h9 _x12 h0 h3 h1 h2 h8
  have h21 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c384 h h8 h9 h21 h1 h4 t
  have h23 : ¬ p false 4 5 := fun t => c386 h h2 h9 h21 h3 t h4
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h26 : ¬ p true 0 4 := fun t => c585 h t h6 h19 h24 h13 h17
  exact c2306 h h7 h26 h11 h20 _x34 _x27 h17 _x36 h18 h19 h25 h24
theorem c10772 (_x18 : p false 3 6) (_x36 : p true 2 6) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c690 h _x6 t _x17 _x14 _x13 _x20
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 1 6 := fun t => c422 h _x5 _x1 t _x20 _x13 _x14
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c732 h _x6 _x5 _x14 _x13 t _x18
  have h5 : ¬ p false 1 4 := fun t => c522 h _x5 _x1 t _x20 _x18 _x17
  have h6 : ¬ p false 0 2 := fun t => c642 h _x5 t _x13 _x20 _x18 _x17
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  exact c221 h h1 h9 _x36 h3 h8 h7
theorem c10773 (_x42 : p true 5 6) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 0 3 := fun t => c690 h h1 t _x17 _x14 h0 h2
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 0 2 := fun t => c317 h h4 t _x28 _x31 _x42 _x39
  have h6 : ¬ p true 0 1 := fun t => c295 h h4 t _x31 _x42 _x36 _x33
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : ¬ p false 3 4 := fun t => c646 h h1 h7 _x14 _x17 t h2
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c837 h _x31 t h9 _x33 _x36 _x42
  have h11 : ¬ p true 4 5 := fun t => c861 h _x32 _x31 t h9 _x33 _x36
  exact c1049 h h6 h5 _x26 _x27 h10 _x34 h11 _x41
theorem c10774 (_x28 : p true 1 2) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : ¬ p false 3 6 := fun t => c10772 h t _x36 h3 _x1 _x17 _x14 h2 h1 h0
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c690 h h1 t _x17 _x14 h2 h3
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p false 1 6 := fun t => c422 h h0 _x1 t h3 h2 _x14
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p false 1 5 := fun t => c406 h h1 _x1 t _x14 h2 h3
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : ¬ p true 5 6 := fun t => c10773 h t _x28 h5 _x36 h9 h11 _x41 h12 _x17 _x14 _x34 _x27 _x26
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c394 h h1 _x1 t h2 _x14 h14
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c10770 h _x28 h5 t h15 h3 _x1 _x12 _x17 _x14 h2 h1 h0)
  have h18 : ¬ p true 0 4 := fun t => c241 h t h7 h12 _x36 h9 h16
  have h19 : ¬ p false 0 2 := fun t => c646 h h1 t _x14 _x17 h17 h3
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c221 h h7 h20 _x36 h9 h16 t
  have h22 : ¬ p true 2 5 := fun t => c333 h h7 h20 t h11 h9 h5
  have h23 : ¬ p true 3 5 := fun t => c341 h h7 h20 _x36 h9 h11 t
  exact c1793 h h18 _x34 h21 _x41 _x26 h22 h23 h13
theorem c10775 (_x41 : ¬ p true 4 6) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c10771 h t _x41 _x12 _x34 _x27 _x29)
  have h10 : ¬ p true 1 2 := fun t => c10774 h t h9 _x41 h0 _x12 h2 h3 _x34 _x27 h6
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c494 h h5 h7 h3 h11 t h8
  have h13 : ¬ p false 5 6 := fun t => c384 h h7 h0 h11 h4 h8 t
  have h14 : ¬ p false 4 5 := fun t => c386 h h5 h0 h11 h3 t h8
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  exact c801 h h15 _x29 h1 h9 h16 h17
theorem c10776 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c710 h _x6 t _x13 _x14 _x17 _x18
  have h1 : ¬ p false 1 2 := fun t => c266 h _x6 _x1 t _x14 _x17 _x18
  have h2 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h3 : ¬ p false 1 3 := fun t => c278 h _x6 _x1 t _x17 _x14 _x15
  have h4 : ¬ p false 1 6 := fun t => c496 h _x6 _x5 _x14 _x13 _x9 t
  have h5 : ¬ p false 4 6 := fun t => c522 h _x5 _x1 _x9 t _x18 _x17
  have h6 : ¬ p false 4 5 := fun t => c398 h _x6 _x1 _x9 t _x14 _x15
  have h7 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  exact c1263 h h1 h3 h7 h4 h0 h2 h6 h5
theorem c10777 (_x31 : ¬ p true 1 5) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 1 4 := fun t => c10776 h t _x18 h7 h6 h5 h4 h3 h2 h1
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 0 4 := fun t => c710 h h2 t h3 h4 h5 _x18
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h15 : ¬ p false 0 3 := fun t => c288 h t h6 h14 h4 h7 _x18
  have h16 : ¬ p false 4 5 := fun t => c410 h h2 h6 h14 t h3 h7
  have h17 : ¬ p false 0 2 := fun t => c292 h t h6 h14 h5 _x18 h7
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h21 : ¬ p true 1 6 := fun t => c237 h h11 h18 h13 _x28 t h12
  have h22 : ¬ p true 2 5 := fun t => c109 h h11 h18 _x29 _x28 t h19
  exact c6930 h _x28 _x31 _x27 h0 _x36 h20 h9 h12 h18 h19 h22 h21
theorem c10778 (_x19 : p false 4 5) (_x25 : p true 0 4) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c418 h _x5 _x1 t _x15 _x13 _x19
  have h1 : ¬ p false 0 3 := fun t => c694 h _x6 t _x17 _x19 _x13 _x15
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  exact c237 h _x25 h3 _x33 _x28 h2 _x41
theorem c10779 (_x18 : p false 3 6) (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h4 t h0 h5
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h9 : ¬ p false 1 3 := fun t => c278 h h3 h8 t h4 h7 h5
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : ¬ p false 1 2 := fun t => c266 h h3 h8 t h7 h4 _x18
  have h13 : ¬ p false 0 4 := fun t => c710 h h3 t h0 h7 h4 _x18
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10777 h t _x18 _x28 _x36 _x12 _x34 _x27 _x29)
  have h16 : ¬ p false 4 5 := fun t => c10778 h t h14 _x28 h5 h10 h8 h11 h4 h0 h3 h2
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 0 2 := fun t => c85 h h14 t h11 _x29 h15 h17
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c304 h h19 h8 t _x18 h4 h7
  have h21 : ¬ p false 4 6 := fun t => c642 h h2 h19 h0 t _x18 h4
  have h22 : ¬ p false 1 5 := fun t => c292 h h19 h8 t h4 _x18 h5
  exact c1263 h h12 h9 h22 h20 h13 h6 h16 h21
theorem c10780 (_x9 : p false 1 4) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c394 h _x6 _x1 _x9 _x13 _x14 t
  have h1 : ¬ p true 5 6 := fun t => c10711 h _x15 t _x28 _x41 _x9 _x33 _x17 _x13 _x6 _x5
  exact c21 h h0 h1
theorem c10781 (_x19 : p false 4 5) (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p false 1 6 := fun t => c418 h _x5 _x1 t _x15 _x13 _x19
  have h4 : ¬ p false 1 5 := fun t => c410 h _x6 _x1 t _x19 _x13 _x15
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10450 h _x15 h3 _x18 _x19 h0 _x1 _x17 _x9 t _x12 _x13 _x6)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : ¬ p false 5 6 := fun t => c392 h _x4 _x1 h5 _x15 t _x19
  have h8 : ¬ p true 5 6 := fun t => c745 h h6 _x28 h2 h1 _x41 t
  exact c21 h h7 h8
theorem c10782 (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x28 : p true 1 2) (_x15 : p false 2 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p false 4 5 := fun t => c10781 h t _x4 _x9 _x18 _x28 _x15 _x41 _x1 _x12 _x17 _x13 _x6 _x5
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c751 h t _x28 h2 h1 _x41 h4
  have h6 : ¬ p true 5 6 := fun t => c753 h h0 _x28 h2 h1 t h4
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  exact c414 h _x4 _x1 h7 h8 _x15 _x13
theorem c10783 (_x28 : p true 1 2) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h4 t h0 h5
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h9 : ¬ p false 1 3 := fun t => c278 h h3 h8 t h4 h7 h5
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : ¬ p false 3 6 := fun t => c10779 h t _x28 _x36 _x12 _x34 _x27 _x29
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 1 4 := fun t => c10780 h t _x28 h5 h10 h8 h11 h4 h7 h0 h3 h2
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c10770 h _x28 h13 h6 h14 t h8 _x12 h4 h7 h0 h3 h2
  have h17 : ¬ p false 0 4 := fun t => c10782 h t h14 h12 _x28 h5 h10 h8 _x12 h4 h0 h3 h2
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c145 h h18 t _x28 h11 h13 h10
  have h20 : ¬ p true 0 2 := fun t => c193 h h18 t _x28 _x29 h13 h10
  have h21 : ¬ p false 4 5 := fun t => c10778 h t h18 _x28 h5 h10 h8 h11 h4 h0 h3 h2
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c1629 h t h9 _x12 h12 h17 h14 h21 h16)
  have h24 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t h22 h10 h13
  have h25 : ¬ p true 1 5 := fun t => c751 h t _x28 h11 h13 h10 h22
  have h26 : ¬ p true 5 6 := fun t => c753 h h15 _x28 h11 h13 t h22
  have h27 : ¬ p false 1 6 := fun t => c300 h h23 h8 t h5 h7 h4
  have h28 : p true 1 6 := Classical.byContradiction (fun t => c11 h h27 t)
  have h29 : ¬ p true 0 3 := fun t => c237 h h18 t h11 _x28 h28 h10
  have h30 : ¬ p true 3 5 := fun t => c747 h h28 _x28 h11 t h22 h10
  exact c1105 h h19 h20 h29 _x27 h25 h24 h30 h26
theorem c10784 (_x9 : p false 1 4) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c10783 h t _x36 _x12 _x34 _x27 _x29
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 3 4 := fun t => c736 h h4 h3 h5 t h1 h6
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h13 : ¬ p false 5 6 := fun t => c394 h h4 h10 _x9 h1 h12 t
  have h14 : ¬ p false 0 3 := fun t => c48 h t h10 _x9 h1 h12 h5
  have h15 : ¬ p false 1 5 := fun t => c492 h h4 h3 t _x9 h1 h6
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c10665 h h6 t h0 _x9 h9 h10 h11 _x34 _x27 _x29)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  exact c537 h h18 h16 h19 h17 h9 h8
theorem c10785 (_x10 : p false 1 5) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10784 h t _x36 _x12 _x34 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h7 : ¬ p true 1 2 := fun t => c10783 h t _x36 _x12 _x34 _x27 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c270 h h4 h6 h8 h2 t h5
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 3 4 := fun t => c736 h h12 h4 h5 t h11 h2
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h16 : ¬ p false 1 3 := fun t => c278 h h12 h6 t h5 h15 h2
  have h17 : ¬ p false 4 6 := fun t => c406 h h12 h6 _x10 h15 h11 t
  have h18 : ¬ p false 4 5 := fun t => c410 h h12 h6 _x10 t h11 h2
  have h19 : ¬ p false 0 3 := fun t => c362 h h12 t h5 _x10 h8 h2
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c1629 h h19 h16 _x12 h9 t h0 h18 h17)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h23 : ¬ p false 1 6 := fun t => c478 h h12 h21 h11 h15 _x10 t
  have h24 : ¬ p false 5 6 := fun t => c414 h h21 h6 _x10 t h2 h11
  have h25 : ¬ p true 0 1 := fun t => c10756 h _x10 h21 h8 h10 h2 h1 t h5 h11 h12
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h28 : p true 0 4 := Classical.byContradiction (fun t => c2305 h h25 h3 t h26 h7 _x34 _x27 h1 _x36 h14 h27)
  exact c561 h h28 h22 _x29 h26 h27 h20
theorem c10786 (_x25 : ¬ p true 0 4) (_x35 : ¬ p true 2 5) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x28 : ¬ p true 1 2) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c938 h t _x25 _x26 _x27 _x28 _x34 _x35 _x36)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c943 h t _x25 _x26 _x27 _x28 _x34 _x35 _x36)
  have h5 : ¬ p true 5 6 := fun t => c537 h h3 h4 _x31 t _x41 _x37
  have h6 : ¬ p true 4 5 := fun t => c533 h h3 h4 _x31 t _x41 _x39
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  exact c382 h h2 _x1 h0 h1 h8 h7
theorem c10787 (_x19 : p false 4 5) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c28 h t _x1 _x7 _x13 _x19 _x17
  have h1 : ¬ p false 5 6 := fun t => c382 h _x6 _x1 _x7 _x13 _x19 t
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c557 h _x25 h2 _x29 _x31 h3 _x41
theorem c10788 (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 1 3 := fun t => c278 h h6 h1 t h3 h4 h9
  have h11 : ¬ p false 3 4 := fun t => c736 h h6 h8 h3 t h5 h9
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 1 2 := fun t => c10783 h t _x36 _x12 _x34 _x27 _x29
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c270 h h8 h1 h14 h9 t h3
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p false 1 4 := fun t => c10784 h t _x36 _x12 _x34 _x27 _x29
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p false 1 5 := fun t => c10785 h t _x36 _x12 _x34 _x27 _x29
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c849 h h20 h18 h0 h16 h2 t
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c10786 h t h21 h20 h16 h13 h12 _x36 h0 h1 _x34 _x27 h7)
  have h23 : ¬ p false 4 5 := fun t => c10787 h t h22 h20 h14 h0 h1 h3 h5 h6 _x29
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h23 t)
  have h25 : ¬ p true 5 6 := fun t => c2290 h _x29 h20 h13 _x34 _x27 h18 _x36 h16 h24 h0 t
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h25)
  have h27 : ¬ p false 4 6 := fun t => c384 h h8 h1 h14 h5 t h26
  have h28 : ¬ p false 0 3 := fun t => c272 h t h1 h14 h9 h26 h3
  have h29 : p false 0 4 := Classical.byContradiction (fun t => c1629 h h28 h10 _x12 h15 t h17 h23 h27)
  have h30 : p true 0 3 := Classical.byContradiction (fun t => c3 h h28 t)
  have h31 : ¬ p false 1 6 := fun t => c426 h h29 h1 t h26 h4 h5
  have h32 : ¬ p true 1 6 := fun t => c581 h h22 h30 h16 t h20 h24
  exact c11 h h31 h32
theorem c10789 (_x31 : ¬ p true 1 5) (_x18 : p false 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c10788 h t _x12 _x34 _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 0 4 := fun t => c710 h h6 t h1 h2 h0 _x18
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 0 3 := fun t => c229 h h8 t _x29 _x28 h5 h4
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c48 h h10 h3 t h1 h2 h0
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : ¬ p true 0 1 := fun t => c157 h h8 t _x29 h12 h5 h4
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c732 h h6 h15 h2 h1 t _x18
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p false 4 6 := fun t => c10772 h _x18 h5 t h3 h0 h2 h1 h6 h15
  have h19 : ¬ p false 1 2 := fun t => c266 h h6 h3 t h2 h0 _x18
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h21 : ¬ p false 2 6 := fun t => c288 h h10 h3 h20 h2 t _x18
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c1480 h t h19 _x12 h21 h7 h11 h16 h18)
  have h23 : ¬ p false 1 6 := fun t => c304 h h22 h3 t _x18 h0 h2
  have h24 : ¬ p false 4 5 := fun t => c638 h h6 h22 h1 t h0 _x18
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h27 : ¬ p true 2 5 := fun t => c807 h h25 _x29 h17 h26 t h5
  have h28 : ¬ p true 3 5 := fun t => c747 h h25 _x28 h12 t h26 h4
  have h29 : ¬ p true 5 6 := fun t => c743 h h25 _x28 h12 h17 h26 t
  have h30 : ¬ p true 0 2 := fun t => c205 h h8 t h12 _x29 h25 h4
  exact c1105 h h13 h30 h9 _x27 _x31 h27 h28 h29
theorem c10790 (_x18 : p false 3 6) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10788 h t _x12 _x34 _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c732 h h7 h9 h5 h6 t _x18
  have h11 : ¬ p false 1 2 := fun t => c266 h h7 h2 t h5 h4 _x18
  have h12 : ¬ p false 0 4 := fun t => c710 h h7 t h6 h5 h4 _x18
  have h13 : ¬ p false 4 6 := fun t => c10772 h _x18 h0 t h2 h4 h5 h6 h7 h9
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : ¬ p true 0 3 := fun t => c229 h h14 t _x29 _x28 h0 h1
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c48 h h16 h2 t h6 h5 h4
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10789 h t _x18 _x28 _x12 _x34 _x27 _x29)
  have h19 : ¬ p true 4 5 := fun t => c799 h h18 _x29 h3 h0 h1 t
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p false 0 2 := fun t => c638 h h7 t h6 h20 h4 _x18
  have h22 : ¬ p false 2 6 := fun t => c694 h h7 h16 h4 h20 h6 t
  exact c1480 h h21 h11 _x12 h22 h12 h17 h10 h13
theorem c10791 (_x31 : ¬ p true 1 5) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 0 3 := fun t => c48 h t _x1 _x9 h0 _x14 _x17
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c496 h _x6 h5 _x14 h0 _x9 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c237 h t h2 h3 _x28 h7 _x41
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c42 h h9 _x1 t _x17 _x14 h0
  have h11 : ¬ p false 5 6 := fun t => c394 h _x6 _x1 _x9 h0 _x14 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p false 2 6 := fun t => c10780 h _x9 _x28 t _x41 _x1 h3 _x17 _x14 h0 _x6 h5
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h15 : ¬ p false 4 6 := fun t => c406 h _x6 _x1 h14 _x14 h0 t
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c1732 h h1 h10 _x12 t h6 h13 h15 h11)
  have h17 : ¬ p false 0 2 := fun t => c52 h t _x1 _x9 h16 _x17 _x14
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p true 1 4 := fun t => c197 h h2 h18 _x28 t _x41 _x39
  have h20 : ¬ p true 3 4 := fun t => c201 h h2 h18 _x28 h7 _x41 t
  have h21 : ¬ p true 3 5 := fun t => c321 h h2 h18 _x28 h7 h12 t
  have h22 : ¬ p true 2 5 := fun t => c337 h h2 h18 t h12 h7 _x29
  exact c1811 h h8 h19 _x34 h20 h4 _x31 h22 h21
theorem c10792 (_x9 : p false 1 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 5 6 := fun t => c394 h _x6 _x1 _x9 h1 _x14 t
  have h3 : ¬ p false 0 3 := fun t => c48 h t _x1 _x9 h1 _x14 _x17
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10791 h t _x9 _x39 _x28 _x41 _x1 _x12 _x17 _x14 _x34 _x6 _x29)
  have h7 : ¬ p true 3 4 := fun t => c745 h h6 _x28 h0 t _x41 h4
  have h8 : ¬ p true 0 2 := fun t => c317 h h5 t _x28 h6 h4 _x39
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  exact c52 h h10 _x1 _x9 h9 _x17 _x14
theorem c10793 (_x16 : p false 3 4) (_x20 : ¬ p false 4 6) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 2 := fun t => c26 h h2 _x1 t _x13 _x16 _x17
  have h4 : ¬ p false 0 2 := fun t => c64 h t _x1 _x10 _x17 _x16 _x13
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c7057 h _x12 _x9 h3 _x18 _x6 t _x10 _x16 _x20 _x1)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  exact c225 h h5 h6 _x36 _x41 h0 _x29
theorem c10794 (_x40 : ¬ p true 4 5) (_x7 : ¬ p false 1 2) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x32 : p true 1 6) (_x15 : ¬ p false 2 6) (_x25 : ¬ p true 0 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x31 : ¬ p true 1 5) (_x9 : ¬ p false 1 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p true 3 5 := fun t => c7894 h _x15 _x7 _x1 h3 _x16 _x20 _x12 _x39 _x28 _x13 _x29 _x9 t
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c3584 h _x39 _x40 _x28 _x32 h1 _x31 _x29 h2 _x41 h0 t h4 _x36)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c1101 h _x22 _x23 _x25 _x27 _x31 t h4 _x40)
  exact c797 h h1 _x29 h2 h6 h5 _x41
theorem c10795 (_x24 : p true 0 3) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x8 : ¬ p false 1 3) (_x25 : ¬ p true 0 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x31 : ¬ p true 1 5) (_x9 : ¬ p false 1 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 1 := fun t => c175 h _x24 t h3 _x41 _x36 h4
  have h7 : ¬ p true 0 2 := fun t => c225 h _x24 t _x36 _x41 h3 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 0 3 := fun t => c4875 h _x15 h1 t h8 _x1
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c1732 h h9 _x8 _x12 _x16 _x11 _x15 _x20 t)
  have h11 : ¬ p false 1 2 := fun t => c474 h h5 h1 _x13 t h2 h10
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c10794 h t h11 h7 h6 h0 _x15 _x25 _x16 _x20 _x31 _x9 _x39 _x28 _x36 _x41 _x1 _x12 _x13 _x27 _x29)
  have h13 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t h12 _x41 _x39
  have h14 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 h12 t
  have h15 : ¬ p true 5 6 := fun t => c801 h h3 _x29 h4 _x36 t h12
  exact c1100 h h6 h7 _x25 _x27 _x31 h13 h14 h15
theorem c10796 (_x25 : ¬ p true 0 4) (_x31 : ¬ p true 1 5) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c10788 h t _x12 _x34 _x27 _x29)
  have h6 : ¬ p false 3 6 := fun t => c10790 h t _x28 _x12 _x34 _x27 _x29
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : ¬ p false 1 4 := fun t => c10792 h t h8 _x28 h4 h3 _x12 h2 h7 _x34 h0 _x29
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h11 : ¬ p false 4 6 := fun t => c406 h h0 h3 h10 h7 h1 t
  have h12 : ¬ p false 3 4 := fun t => c10793 h t h11 h10 h9 h6 h5 h4 h3 _x12 h2 h1 h0 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h19 : ¬ p false 1 3 := fun t => c42 h h18 h3 t h2 h7 h1
  have h20 : ¬ p false 2 6 := fun t => c10782 h h18 h9 h6 _x28 t h4 h3 _x12 h2 h1 h0 h17
  have h21 : ¬ p false 1 6 := fun t => c478 h h0 h18 h1 h7 h10 t
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h21 t)
  have h23 : ¬ p true 0 3 := fun t => c10795 h t h21 h20 h19 _x25 h12 h11 _x31 h9 h8 _x28 h5 h4 h3 _x12 h1 _x27 _x29
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c10766 h _x31 h13 _x28 t h23 _x25 h5 h4 h14 h15 _x34 _x27 _x29)
  have h26 : ¬ p false 0 2 := fun t => c3932 h h4 h0 h17 h18 h24 t h3
  have h27 : ¬ p false 1 2 := fun t => c126 h h18 h24 h2 h10 t h1
  have h28 : ¬ p true 0 1 := fun t => c173 h h25 t h14 h13 h8 h5
  have h29 : p false 4 5 := Classical.byContradiction (fun t => c1477 h h26 h27 _x12 h20 h9 h12 t h11)
  have h30 : ¬ p true 3 5 := fun t => c7894 h h20 h27 h3 h29 h12 h11 _x12 h8 _x28 h1 _x29 h9 t
  have h31 : p true 5 6 := Classical.byContradiction (fun t => c4035 h h15 h14 _x29 h13 h8 h30 _x28 h5 h22 h4 t)
  have h32 : ¬ p true 2 5 := fun t => c797 h h14 _x29 h15 t h31 h4
  have h33 : ¬ p true 4 5 := fun t => c801 h h14 _x29 h15 h5 h31 t
  exact c3902 h h28 _x31 h15 h13 h33 h5 h8 h14 h30 h22 h32 _x28
theorem c10797 (_x40 : p true 4 5) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t _x40 _x41 _x39
  have h1 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 _x40 t
  have h2 : ¬ p true 5 6 := fun t => c801 h _x30 _x29 _x33 _x36 t _x40
  exact c1105 h _x22 _x23 _x24 _x27 _x31 h0 h1 h2
theorem c10798 (_x31 : ¬ p true 1 5) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h5 : ¬ p false 3 6 := fun t => c10790 h t _x28 _x12 _x34 _x27 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p false 1 4 := fun t => c10792 h t h6 _x28 h4 h3 _x12 h2 h1 _x34 h0 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c10788 h t _x12 _x34 _x27 _x29)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h13 : ¬ p false 4 6 := fun t => c406 h h0 h3 h12 h1 h11 t
  have h14 : ¬ p false 3 4 := fun t => c10793 h t h13 h12 h7 h5 h9 h4 h3 _x12 h2 h11 h0 _x29
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c10796 h t _x31 _x28 _x12 _x34 _x27 _x29)
  have h16 : ¬ p true 0 1 := fun t => c145 h h15 t _x28 h10 h6 h4
  have h17 : ¬ p true 0 3 := fun t => c249 h h15 t h6 h9 _x28 h8
  have h18 : ¬ p true 0 2 := fun t => c193 h h15 t _x28 _x29 h6 h4
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h20 : ¬ p true 4 5 := fun t => c10797 h t h18 h17 h16 _x31 h8 h6 _x28 h9 h4 h10 _x27 _x29
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h22 : ¬ p false 1 2 := fun t => c28 h h19 h3 t h11 h21 h2
  have h23 : ¬ p false 2 6 := fun t => c694 h h0 h19 h2 h21 h11 t
  have h24 : ¬ p true 3 5 := fun t => c7894 h h23 h22 h3 h21 h14 h13 _x12 h6 _x28 h11 _x29 h7 t
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c1106 h h16 h18 h17 _x27 _x31 t h24 h20)
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c1103 h h16 h18 h17 _x27 _x31 h24 h20 t)
  exact c797 h h8 _x29 h10 h25 h26 h4
theorem c10799 (_x24 : p true 0 3) (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h6 : ¬ p false 3 6 := fun t => c10790 h t _x28 _x12 _x34 _x27 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c10792 h t h7 _x28 h0 h5 _x12 h4 h3 _x34 h2 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10798 h t _x28 _x12 _x34 _x27 _x29)
  have h11 : ¬ p true 2 5 := fun t => c849 h h10 h9 h0 h7 h1 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c10788 h t _x12 _x34 _x27 _x29)
  have h13 : ¬ p true 3 5 := fun t => c847 h h10 h9 h0 h12 h1 t
  have h14 : ¬ p true 4 5 := fun t => c751 h h10 _x28 h1 h7 h0 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : ¬ p true 0 4 := fun t => c229 h t _x24 _x29 _x28 h12 h0
  have h19 : ¬ p true 0 1 := fun t => c175 h _x24 t h9 h0 h12 h1
  have h20 : ¬ p true 0 2 := fun t => c225 h _x24 t h12 h0 h9 _x29
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c1097 h h19 h20 h18 _x27 h11 h13 h14 t)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h24 : ¬ p false 1 3 := fun t => c42 h h21 h5 t h4 h3 h15
  have h25 : ¬ p false 2 6 := fun t => c10782 h h21 h8 h6 _x28 t h0 h5 _x12 h4 h15 h2 h17
  have h26 : ¬ p true 3 4 := fun t => c745 h h10 _x28 h1 t h0 h22
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h26)
  have h28 : ¬ p false 1 2 := fun t => c26 h h17 h5 t h15 h27 h4
  have h29 : ¬ p false 1 5 := fun t => c64 h h23 h5 t h4 h27 h15
  have h30 : ¬ p false 4 6 := fun t => c646 h h2 h23 h3 h4 h27 t
  have h31 : ¬ p false 5 6 := fun t => c634 h h2 h23 h15 h27 h4 t
  exact c1362 h h28 h24 h8 h29 h25 h6 h30 h31
theorem c10800 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x38 : ¬ p true 3 5) (_x31 : p true 1 5) (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h2 : ¬ p true 4 5 := fun t => c751 h _x31 _x28 _x33 h1 _x41 t
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h5 : ¬ p false 2 6 := fun t => c694 h h0 h4 _x17 h3 _x13 t
  have h6 : ¬ p false 1 2 := fun t => c28 h h4 _x1 t _x13 h3 _x17
  have h7 : ¬ p false 4 6 := fun t => c690 h h0 h4 _x17 _x14 _x13 t
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h9 : ¬ p true 2 5 := fun t => c849 h _x31 h8 _x41 h1 _x33 t
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p false 1 3 := fun t => c42 h h10 _x1 t _x17 _x14 _x13
  have h12 : ¬ p false 0 2 := fun t => c3932 h _x41 h0 _x5 h10 h4 t _x1
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c177 h h13 t h8 _x41 h1 _x33
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c1092 h h14 _x24 _x25 _x27 h9 _x38 h2 t)
  have h16 : ¬ p true 3 4 := fun t => c745 h _x31 _x28 _x33 t _x41 h15
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c60 h h4 _x1 t _x14 _x13 h17
  have h19 : ¬ p false 5 6 := fun t => c682 h h0 h4 h17 _x13 _x14 t
  exact c1362 h h6 h11 _x9 h18 h5 _x18 h7 h19
theorem c10801 (_x28 : p true 1 2) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10788 h t _x12 _x34 _x27 _x29)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c10790 h t _x28 _x12 _x34 _x27 _x29
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p false 1 4 := fun t => c10792 h t h11 _x28 h1 h2 _x12 h4 h5 _x34 h7 _x29
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10798 h t _x28 _x12 _x34 _x27 _x29)
  have h15 : ¬ p true 4 5 := fun t => c751 h h14 _x28 h3 h11 h1 t
  have h16 : ¬ p true 3 5 := fun t => c847 h h14 h13 h1 h0 h3 t
  have h17 : ¬ p true 2 5 := fun t => c849 h h14 h13 h1 h11 h3 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h19 : ¬ p true 0 3 := fun t => c10799 h t _x28 _x12 _x34 _x27 _x29
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 4 6 := fun t => c690 h h7 h20 h4 h5 h6 t
  have h22 : ¬ p false 1 2 := fun t => c28 h h20 h2 t h6 h18 h4
  have h23 : ¬ p false 2 6 := fun t => c694 h h7 h20 h4 h18 h6 t
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c10800 h t h19 h16 h14 h12 h10 _x28 h1 h2 h3 h4 h5 h6 _x27 h9)
  have h25 : ¬ p true 0 1 := fun t => c145 h h24 t _x28 h3 h11 h1
  have h26 : ¬ p true 0 2 := fun t => c193 h h24 t _x28 _x29 h11 h1
  have h27 : p true 5 6 := Classical.byContradiction (fun t => c1102 h h25 h26 h19 _x27 h17 h16 h15 t)
  have h28 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h26)
  have h29 : ¬ p true 3 4 := fun t => c745 h h14 _x28 h3 t h1 h27
  have h30 : ¬ p false 1 3 := fun t => c44 h h28 h2 t h4 h18 h6
  have h31 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h29)
  have h32 : ¬ p false 1 5 := fun t => c60 h h20 h2 t h5 h6 h31
  have h33 : ¬ p false 5 6 := fun t => c682 h h7 h20 h31 h6 h5 t
  exact c1362 h h22 h30 h12 h32 h23 h10 h21 h33
theorem c10802 (_x8 : p false 1 3) (_x32 : p true 1 6) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c42 h t _x1 _x8 _x17 _x14 _x13
  have h3 : ¬ p false 0 2 := fun t => c90 h h1 t _x13 _x9 _x8 _x17
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  exact c205 h h4 h5 _x33 _x29 _x32 _x41
theorem c10803 (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : ¬ p true 1 2 := fun t => c10801 h t _x12 _x34 _x27 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c26 h h3 h1 h6 h0 t h4
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 1 6 := fun t => c496 h h12 h3 h11 h0 _x9 t
  have h14 : ¬ p false 5 6 := fun t => c394 h h12 h1 _x9 h0 h11 t
  have h15 : ¬ p false 0 3 := fun t => c48 h t h1 _x9 h0 h11 h4
  have h16 : ¬ p false 4 6 := fun t => c494 h h12 h3 h11 h6 _x9 t
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h20 : ¬ p false 1 3 := fun t => c10802 h t h17 _x9 h9 h1 h10 h4 h11 h0 _x29
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c1732 h h15 h20 _x12 h7 h13 t h16 h14)
  have h22 : ¬ p false 1 5 := fun t => c492 h h12 h3 t _x9 h0 h21
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c10665 h h21 t h5 _x9 h9 h1 h10 _x34 _x27 _x29)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c10 h h22 t)
  exact c537 h h19 h23 h24 h18 h9 h8
theorem c10804 (_x15 : p false 2 6) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x36 : p true 2 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 4 6 := fun t => c406 h _x6 _x1 _x10 _x14 _x13 t
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 3 6 := fun t => c266 h _x6 _x1 _x7 _x14 _x17 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 1 3 := fun t => c278 h _x6 _x1 t _x17 _x14 _x15
  have h5 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 _x10 t _x13 _x15
  have h6 : ¬ p false 0 3 := fun t => c362 h _x6 t _x17 _x10 _x7 _x15
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c1629 h h6 h4 _x12 h2 t _x9 h5 h0)
  have h9 : ¬ p true 5 6 := fun t => c801 h h1 _x29 h3 _x36 t h7
  have h10 : ¬ p false 5 6 := fun t => c414 h h8 _x1 _x10 t _x15 _x13
  exact c21 h h10 h9
theorem c10805 (_x21 : p false 5 6) (_x2 : p false 0 2) (_x24 : p true 0 3) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x36 : p true 2 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 6 := fun t => c406 h _x6 _x1 _x10 _x14 _x13 t
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : ¬ p false 3 6 := fun t => c266 h _x6 _x1 _x7 _x14 _x17 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p false 0 4 := fun t => c474 h _x6 t _x13 _x7 _x10 _x21
  have h5 : ¬ p false 1 3 := fun t => c310 h _x6 _x2 _x7 t _x17 _x21
  have h6 : ¬ p false 4 5 := fun t => c382 h _x6 _x1 _x7 _x13 t _x21
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c1629 h t h5 _x12 h2 h4 _x9 h6 h0)
  have h9 : ¬ p true 1 6 := fun t => c241 h h7 _x24 h3 _x36 t h1
  have h10 : ¬ p false 1 6 := fun t => c364 h _x6 h8 _x17 _x14 _x7 t
  exact c11 h h10 h9
theorem c10806 (_x24 : p true 0 3) (_x10 : p false 1 5) (_x9 : ¬ p false 1 4) (_x7 : p false 1 2) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c10804 h t _x10 _x9 _x7 _x36 _x1 _x12 _x17 _x14 _x13 _x6 _x29
  have h1 : ¬ p false 4 6 := fun t => c406 h _x6 _x1 _x10 _x14 _x13 t
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c26 h h4 _x1 _x7 _x13 t _x17
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 0 2 := fun t => c225 h _x24 t _x36 _x41 h2 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c10805 h t h8 _x24 _x10 _x9 _x7 _x36 _x1 _x12 _x17 _x14 _x13 _x6
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c801 h h2 _x29 h6 _x36 h10 t
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c28 h t _x1 _x7 _x13 h12 _x17
  have h14 : ¬ p false 1 6 := fun t => c500 h _x6 h4 h12 _x13 _x7 t
  have h15 : ¬ p false 1 3 := fun t => c44 h h8 _x1 t _x17 h12 _x13
  exact c1732 h h13 h15 _x12 h5 h14 h0 h1 h9
theorem c10807 (_x31 : ¬ p true 1 5) (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10803 h t _x12 _x34 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 1 2 := fun t => c10801 h t _x12 _x34 _x27 _x29
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : ¬ p false 3 6 := fun t => c266 h h5 h2 h7 h4 h3 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c10788 h t _x12 _x34 _x27 _x29)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h15 : ¬ p true 0 3 := fun t => c10806 h t h14 h0 h7 h10 h11 h2 _x12 h3 h4 h13 h5 _x29
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 4 5 := fun t => c28 h h16 h2 h7 h13 t h3
  have h18 : ¬ p false 0 4 := fun t => c126 h t h16 h3 h14 h7 h13
  have h19 : ¬ p false 1 6 := fun t => c364 h h5 h16 h3 h4 h7 t
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h23 : ¬ p true 5 6 := fun t => c801 h h1 _x29 h12 h10 t h20
  have h24 : ¬ p true 2 5 := fun t => c821 h h1 _x29 h9 h10 t h20
  have h25 : ¬ p true 0 1 := fun t => c7982 h h12 h14 h20 h10 t h11 h7 h13 h5 _x29 h1
  have h26 : ¬ p true 0 2 := fun t => c223 h h21 t h10 h9 _x29 h1
  have h27 : ¬ p true 3 5 := fun t => c845 h h22 h1 h20 t h12 h10
  exact c1105 h h25 h26 h15 _x27 _x31 h24 h27 h23
theorem c10808 (_x12 : ¬ p false 2 3) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c10768 h t _x12 _x34 _x27 _x29)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c10775 h t _x12 _x34 _x27 _x29)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c10788 h t _x12 _x34 _x27 _x29)
  have h9 : ¬ p true 1 2 := fun t => c10801 h t _x12 _x34 _x27 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c26 h h4 h6 h10 h1 t h0
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 1 4 := fun t => c10803 h t _x12 _x34 _x27 _x29
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10807 h t _x12 _x34 _x27 _x29)
  have h16 : ¬ p true 4 5 := fun t => c799 h h15 _x29 h5 h8 h7 t
  have h17 : ¬ p true 5 6 := fun t => c837 h h15 h14 h12 h5 h8 t
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  exact c382 h h2 h6 h10 h1 h18 h19
theorem c10809 (_x28 : p true 1 2) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c734 h _x6 h2 _x17 _x12 h0 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 3 6 := fun t => c10700 h t h4 _x9 _x1 _x33 _x17 _x14 h0 _x6 _x29
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 0 4 := fun t => c145 h t h7 _x28 _x33 h6 h4
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c706 h _x6 h9 h0 _x12 _x17 t
  have h11 : ¬ p false 1 2 := fun t => c130 h h2 h9 _x9 t _x12 _x17
  have h12 : ¬ p false 1 3 := fun t => c132 h h2 h9 _x9 t _x12 _x14
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : ¬ p false 2 6 := fun t => c10711 h t h13 _x28 h4 _x9 _x33 _x17 h0 _x6 h2
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c10674 h h14 h11 h12 h10 h3 _x9 _x1 _x12 h5 t h0 h2
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c1377 h _x1 h11 h12 t h14 h5 h3 h10)
  have h18 : ¬ p true 0 2 := fun t => c10708 h t h13 h16 h15 h8 h6 h4 h7 _x33 _x34 _x29
  have h19 : ¬ p false 0 2 := fun t => c88 h h9 t _x12 _x17 h17 _x9
  exact c2 h h19 h18
theorem c10810 (_x33 : p true 2 3) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c734 h _x6 h3 _x17 _x12 h1 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p false 3 6 := fun t => c10700 h t h5 _x9 _x1 _x33 _x17 _x14 h1 _x6 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c10809 h t _x33 _x9 _x1 _x12 _x17 _x14 _x34 _x6 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : ¬ p false 0 4 := fun t => c130 h h3 t _x9 h9 _x12 _x17
  have h11 : ¬ p false 2 6 := fun t => c10713 h t h9 h4 h7 h5 _x9 _x1 _x17 _x14 h1 _x6 h3
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  exact c157 h h12 h0 _x29 _x33 h13 h5
theorem c10811 (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x33 : ¬ p true 2 3) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 1 5 := fun t => c492 h _x6 h1 t _x9 h0 h2
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p false 3 4 := fun t => c736 h _x6 h1 _x17 t h0 h2
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : ¬ p false 1 6 := fun t => c496 h _x6 h1 _x14 h0 _x9 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 4 6 := fun t => c734 h _x6 h1 _x17 _x12 h0 t
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h13 : ¬ p false 0 4 := fun t => c706 h _x6 t h0 _x12 _x17 h12
  have h14 : ¬ p false 1 3 := fun t => c816 h _x9 t _x17 h12 h2 h0
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c1283 h _x1 _x7 h14 h3 h13 h5 t h10)
  have h17 : ¬ p false 0 3 := fun t => c9939 h h7 _x36 _x6 _x7 h5 h12 _x12 h13 _x14 t _x1 _x17
  have h18 : ¬ p false 3 6 := fun t => c738 h _x6 h1 h16 h0 _x12 t
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h21 : ¬ p true 0 2 := fun t => c201 h h19 t _x28 h8 h11 h6
  have h22 : ¬ p true 4 5 := fun t => c533 h h19 h9 h4 t h11 h20
  have h23 : ¬ p true 3 5 := fun t => c573 h h15 h19 t h4 h8 h11
  exact c1543 h h21 _x33 _x34 _x36 _x26 h23 h22 _x42
theorem c10812 (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 1 5 := fun t => c492 h h3 h2 t _x9 h0 h4
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h8 : ¬ p false 3 4 := fun t => c736 h h3 h2 h7 t h0 h4
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h12 : ¬ p true 2 3 := fun t => c10810 h t _x9 _x1 h11 h7 h10 _x34 h3 _x29
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p false 4 6 := fun t => c734 h h3 h2 h7 h11 h0 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c10811 h t _x7 _x36 _x28 h12 _x9 _x1 h11 h7 h10 _x34 h3 h1)
  have h17 : ¬ p true 2 5 := fun t => c777 h _x29 _x28 t h16 h15 h9
  have h18 : ¬ p true 0 3 := fun t => c537 h t h13 h6 h16 h15 h9
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c937 h h18 t h1 _x27 h12 _x34 h17 _x36)
  have h21 : ¬ p false 1 3 := fun t => c110 h h2 h19 t _x9 h0 h10
  have h22 : ¬ p true 3 6 := fun t => c535 h h20 h13 h6 h16 t h9
  have h23 : ¬ p false 3 6 := fun t => c8021 h h0 h21 _x1 _x7 h19 h10 h4 h5 h3 h8 t h7
  exact c18 h h23 h22
theorem c10813 (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c496 h h2 h4 h0 h1 _x9 t
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h8 : ¬ p false 4 6 := fun t => c734 h h2 h4 h6 h7 h1 t
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h10 : ¬ p false 3 4 := fun t => c736 h h2 h4 h6 t h1 h9
  have h11 : ¬ p false 1 5 := fun t => c492 h h2 h4 t _x9 h1 h9
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c10812 h t _x36 _x28 _x9 _x1 _x34 _x27 _x29)
  have h13 : ¬ p false 0 4 := fun t => c130 h h4 t _x9 h12 h7 h6
  have h14 : ¬ p false 1 3 := fun t => c378 h h2 h4 h6 t h12 h9
  have h15 : ¬ p false 4 5 := fun t => c498 h h2 h4 t _x9 h12 h9
  exact c1268 h _x1 h14 h11 h5 h13 h10 h15 h8
theorem c10814 (_x31 : ¬ p true 1 5) (_x7 : ¬ p false 1 2) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c734 h _x6 h3 _x17 _x12 h1 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h7 : ¬ p false 0 3 := fun t => c118 h h3 t _x12 h1 _x9 h6
  have h8 : ¬ p false 2 6 := fun t => c492 h _x6 h3 h6 _x9 h1 t
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h10 : ¬ p true 0 4 := fun t => c229 h t h9 _x29 _x28 _x36 h5
  have h11 : ¬ p true 3 4 := fun t => c153 h h9 h0 _x28 _x36 h5 t
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : ¬ p false 5 6 := fun t => c706 h _x6 h12 h1 _x12 _x17 t
  have h14 : ¬ p false 3 6 := fun t => c710 h _x6 h12 h1 _x14 _x17 t
  have h15 : ¬ p false 1 3 := fun t => c132 h h3 h12 _x9 t _x12 _x14
  have h16 : ¬ p false 0 2 := fun t => c88 h h12 t _x12 _x17 h6 _x9
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h19 : ¬ p true 3 5 := fun t => c10674 h h8 _x7 h15 h13 h4 _x9 _x1 _x12 h14 t h1 h3
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h21 : ¬ p true 2 5 := fun t => c269 h h9 h0 _x28 t h17 h18
  have h22 : ¬ p true 1 4 := fun t => c197 h h9 h20 _x28 t h5 h18
  exact c1811 h h10 h22 _x34 h11 h2 _x31 h21 h19
theorem c10815 (_x15 : p false 2 6) (_x31 : p true 1 5) (_x7 : ¬ p false 1 2) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c736 h _x6 h2 _x17 t _x13 _x15
  have h4 : ¬ p false 1 5 := fun t => c492 h _x6 h2 t _x9 _x13 _x15
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h6 : ¬ p true 0 2 := fun t => c161 h t h0 _x29 h5 _x41 _x36
  have h7 : ¬ p true 0 3 := fun t => c153 h t h0 _x28 _x36 _x41 h5
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h10 : ¬ p false 1 3 := fun t => c90 h h2 h8 _x13 _x9 t _x17
  have h11 : ¬ p false 4 5 := fun t => c694 h _x6 h9 _x17 t _x13 _x15
  have h12 : ¬ p false 3 6 := fun t => c8021 h _x13 h10 _x1 _x7 h9 _x14 _x15 h4 _x6 h3 t _x17
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  exact c779 h _x31 _x28 _x36 h14 h5 h13
theorem c10816 (_x10 : p false 1 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x9 : p false 1 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c734 h _x6 h1 _x17 _x12 _x13 t
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c118 h h1 t _x12 _x13 _x9 _x10
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c229 h t h5 _x29 _x28 _x36 h3
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c706 h _x6 h7 _x13 _x12 _x17 t
  have h9 : ¬ p false 0 2 := fun t => c88 h h7 t _x12 _x17 _x10 _x9
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  exact c345 h h5 h11 _x36 h10 _x31 _x29
theorem c10817 (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x11 : ¬ p false 1 6) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c734 h _x6 h1 _x17 _x12 _x13 t
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p false 0 4 := fun t => c706 h _x6 t _x13 _x12 _x17 _x21
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 0 3 := fun t => c229 h h5 t _x29 _x28 _x36 h3
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c682 h _x6 h7 t _x13 _x14 _x21
  have h9 : ¬ p false 4 5 := fun t => c670 h _x6 h7 _x12 _x13 t _x21
  exact c7816 h _x10 _x1 _x11 _x14 h2 h4 h8 h9 _x21 h7 _x6
theorem c10818 (_x4 : p false 0 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c734 h _x6 _x5 _x17 _x12 _x13 t
  have h1 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 _x13 _x14 _x17 t
  have h2 : ¬ p false 1 3 := fun t => c132 h _x5 _x4 _x9 t _x12 _x14
  exact c1377 h _x1 _x7 h2 _x10 _x15 h1 h0 _x21
theorem c10819 (_x7 : ¬ p false 1 2) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 6 := fun t => c496 h _x6 h2 _x14 h0 _x9 t
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 4 6 := fun t => c734 h _x6 h2 _x17 _x12 h0 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10814 h t _x7 _x36 _x28 _x9 _x1 _x12 _x17 _x14 _x34 _x6 _x29)
  have h8 : ¬ p false 2 6 := fun t => c10815 h t h7 _x7 _x36 _x28 _x9 _x1 h6 _x17 _x14 h0 _x6 _x29
  have h9 : ¬ p false 1 5 := fun t => c10816 h t h7 _x36 _x28 _x9 _x12 _x17 h0 _x6 _x29
  have h10 : ¬ p false 5 6 := fun t => c10817 h t h9 _x36 _x28 h3 _x1 _x12 _x17 _x14 h0 _x6 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 0 4 := fun t => c10818 h t h10 h9 h8 _x7 _x9 _x1 _x12 _x17 _x14 h0 _x6 h2
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c229 h h13 t _x29 _x28 _x36 h6
  have h15 : ¬ p true 4 5 := fun t => c393 h h13 h4 _x28 _x36 h11 t
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p false 1 3 := fun t => c110 h h2 h16 t _x9 h0 _x14
  have h19 : ¬ p false 3 6 := fun t => c738 h _x6 h2 h17 h0 _x12 t
  exact c1377 h _x1 _x7 h18 h9 h8 h19 h5 h10
theorem c10820 (_x28 : p true 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c496 h h2 h4 h0 h1 _x9 t
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h8 : ¬ p false 4 6 := fun t => c734 h h2 h4 h6 h7 h1 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c10813 h t _x28 _x9 _x1 _x34 _x27 _x29)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c10819 h t h10 _x28 _x9 _x1 h7 h6 h0 _x34 h2 _x29)
  have h12 : ¬ p false 0 4 := fun t => c130 h h4 t _x9 h11 h7 h6
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c229 h h13 t _x29 _x28 h10 h9
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 1 3 := fun t => c110 h h4 h15 t _x9 h1 h0
  have h17 : ¬ p false 1 5 := fun t => c118 h h4 h15 h7 h1 _x9 t
  have h18 : ¬ p false 4 5 := fun t => c114 h h4 h15 h7 h11 _x9 t
  have h19 : ¬ p false 3 4 := fun t => c122 h h4 h15 t _x9 h11 h0
  exact c1268 h _x1 h16 h17 h5 h12 h19 h18 h8
theorem c10821 (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h1 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h2 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t _x7 _x15
  have h3 : ¬ p false 4 5 := fun t => c498 h _x6 _x5 t _x9 _x7 _x15
  exact c1268 h _x1 h2 h1 _x11 _x4 h0 h3 _x20
theorem c10822 (_x10 : p false 1 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 4 6 := fun t => c734 h _x6 h1 _x17 _x12 h2 t
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h5 : ¬ p false 0 4 := fun t => c130 h h1 t _x9 h4 _x12 _x17
  have h6 : ¬ p false 2 6 := fun t => c10821 h t h5 h4 _x11 _x9 _x1 h3 _x17 h2 _x6 h1
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h12 : ¬ p false 0 3 := fun t => c118 h h1 t _x12 h2 _x9 _x10
  have h13 : ¬ p false 3 6 := fun t => c370 h _x6 h1 _x10 h4 _x12 t
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c1136 h _x1 t h12 h5 _x11 h6 h13 h3)
  have h16 : ¬ p false 5 6 := fun t => c442 h _x6 h15 h2 _x9 _x10 t
  have h17 : ¬ p false 3 4 := fun t => c74 h h1 h15 h4 _x9 t _x17
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h20 : ¬ p true 3 5 := fun t => c509 h h8 h10 _x29 t h18 h11
  have h21 : ¬ p true 1 5 := fun t => c557 h h8 h14 _x29 t h18 h11
  have h22 : ¬ p true 4 5 := fun t => c561 h h8 h14 _x29 h9 h18 t
  have h23 : ¬ p true 0 2 := fun t => c161 h t h10 _x29 h19 h11 h7
  exact c1561 h h23 _x28 _x33 _x34 h0 h21 h20 h22
theorem c10823 (_x16 : p false 3 4) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x4 : ¬ p false 0 4) (_x7 : p false 1 2) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c774 h _x9 _x7 _x14 _x21 t _x16
  have h1 : ¬ p false 0 2 := fun t => c74 h _x5 t _x7 _x9 _x16 _x17
  exact c1136 h _x1 h1 _x3 _x4 _x11 _x15 h0 _x20
theorem c10824 (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c496 h _x6 h1 _x14 _x13 _x9 t
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h6 : ¬ p true 0 2 := fun t => c161 h t h3 _x29 h5 h4 _x36
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c90 h h1 h7 _x13 _x9 t _x17
  exact c10615 h _x21 _x20 _x7 h8 h7 _x1 h2 _x9 _x16 _x14 _x13 _x6
theorem c10825 (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x7 : p false 1 2) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c496 h _x6 h1 _x14 _x13 _x9 t
  have h3 : ¬ p false 2 6 := fun t => c10821 h t _x4 _x7 h2 _x9 _x1 _x20 _x17 _x13 _x6 h1
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c10824 h t _x21 h4 _x7 _x9 _x1 _x20 _x17 _x14 _x13 _x6 _x29)
  have h6 : ¬ p false 0 3 := fun t => c682 h _x6 t h5 _x13 _x14 _x21
  exact c10823 h h5 h6 _x21 h3 _x4 _x7 h2 _x9 _x1 _x20 _x17 _x14 h1
theorem c10826 (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h6 : ¬ p false 4 6 := fun t => c734 h h0 h3 h4 h5 h1 t
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h9 : ¬ p false 1 6 := fun t => c496 h h0 h3 h8 h1 _x9 t
  have h10 : ¬ p true 2 3 := fun t => c10810 h t _x9 _x1 h5 h4 h8 _x34 h0 _x29
  have h11 : ¬ p true 1 2 := fun t => c10820 h t _x9 _x1 _x34 _x27 _x29
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h13 : ¬ p false 0 4 := fun t => c130 h h3 t _x9 h12 h5 h4
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p false 1 5 := fun t => c10822 h t h11 h10 h9 _x9 _x1 h5 h4 _x34 h0 _x29
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p false 5 6 := fun t => c10825 h t h13 h12 _x9 _x1 h6 h4 h8 h1 h0 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c557 h h14 t _x29 h16 h18 h7
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 1 3 := fun t => c110 h h3 h20 t _x9 h1 h8
  have h22 : ¬ p false 4 5 := fun t => c114 h h3 h20 h5 h12 _x9 t
  have h23 : ¬ p false 3 4 := fun t => c122 h h3 h20 t _x9 h12 h8
  exact c1268 h _x1 h21 h15 h9 h13 h23 h22 h6
theorem c10827 (_x4 : p false 0 4) (_x24 : p true 0 3) (_x15 : p false 2 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c706 h _x6 _x4 _x13 _x12 _x17 t
  have h1 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 _x13 _x14 _x17 t
  have h2 : ¬ p false 4 5 := fun t => c724 h _x6 _x4 t _x17 _x12 _x15
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  exact c521 h _x24 _x22 _x30 h5 h3 h4
theorem c10828 (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c201 h _x24 t _x28 _x32 _x41 _x37
  have h1 : ¬ p true 2 3 := fun t => c237 h _x25 _x24 t _x28 _x32 _x41
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1545 h h0 h1 _x34 _x36 _x26 _x31 t _x42)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c1544 h h0 h1 _x34 _x36 _x26 _x31 t _x42)
  exact c545 h _x24 _x22 _x32 _x41 h3 h2
theorem c10829 (_x42 : ¬ p true 5 6) (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 0 4 := fun t => c10827 h t _x24 h8 h7 h5 h4 h3 h2 h1 h0
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c736 h h0 h13 h3 t h1 h8
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p false 4 6 := fun t => c734 h h0 h13 h3 h4 h1 t
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h19 : ¬ p true 2 5 := fun t => c10549 h h14 _x1 h18 h3 h7 _x7 h4 t _x34 h0 _x29
  have h20 : ¬ p true 1 6 := fun t => c10828 h t _x42 h10 _x24 _x31 h15 _x36 _x28 h5 h17 _x34 h12
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 0 2 := fun t => c326 h h0 t h4 h3 h11 h21
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c5148 h h20 h19 _x27 _x36 h12 t _x24 _x31 h7 _x28 h23)
  exact c6930 h _x28 _x31 _x27 h12 _x36 h23 h7 h17 _x24 h24 h19 h20
theorem c10830 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 0 2 := fun t => c201 h _x24 t _x28 _x32 _x41 _x37
  have h2 : ¬ p true 2 3 := fun t => c237 h _x25 _x24 t _x28 _x32 _x41
  have h3 : ¬ p true 4 5 := fun t => c561 h _x25 _x24 _x29 _x32 _x42 t
  exact c1546 h h1 h2 _x34 _x36 h0 _x31 _x38 h3
theorem c10831 (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 3 4 := fun t => c736 h h4 h3 h5 t h1 h6
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h13 : ¬ p false 4 6 := fun t => c734 h h4 h3 h5 h12 h1 t
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h16 : ¬ p false 0 4 := fun t => c10827 h t _x24 h6 h10 h11 h12 h5 h15 h1 h4
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c10829 h t _x24 _x31 _x36 _x7 _x28 _x1 _x34 _x27 _x29)
  have h19 : ¬ p true 3 5 := fun t => c509 h h17 h11 _x29 t h18 h14
  have h20 : ¬ p true 2 5 := fun t => c389 h h17 h11 _x28 t h18 h14
  have h21 : ¬ p true 1 6 := fun t => c10830 h t h19 h18 h17 _x24 _x31 h8 _x36 _x28 h14 _x34 _x29
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c1911 h h2 _x31 h20 h19 _x27 h21 _x36 t)
  have h24 : ¬ p false 0 2 := fun t => c326 h h4 t h12 h5 h0 h22
  have h25 : ¬ p true 0 2 := fun t => c193 h h17 t _x28 _x29 h23 h14
  exact c2 h h24 h25
theorem c10832 (_x31 : ¬ p true 1 5) (_x36 : ¬ p true 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h4 t h0 h5
  have h7 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h11 : ¬ p false 4 6 := fun t => c734 h h3 h2 h4 h10 h0 t
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h14 : ¬ p false 1 3 := fun t => c372 h h3 h2 h13 t h10 h5
  have h15 : ¬ p true 0 3 := fun t => c10831 h t _x31 _x36 _x7 _x28 _x1 _x34 _x27 _x29
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c360 h h2 h16 h10 h5 t h13
  have h18 : ¬ p false 4 5 := fun t => c694 h h3 h16 h4 t h0 h5
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c1278 h _x1 _x7 h14 h17 t h6 h18 h11)
  have h21 : ¬ p false 5 6 := fun t => c706 h h3 h20 h0 h10 h4 t
  have h22 : ¬ p false 3 6 := fun t => c710 h h3 h20 h0 h12 h4 t
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : ¬ p true 2 5 := fun t => c10553 h _x1 h21 h7 _x7 h10 t h0 _x27 _x29
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h26 : ¬ p true 2 3 := fun t => c753 h h8 _x28 t h25 h23 h19
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c937 h h15 t h1 _x27 h26 _x34 h24 _x36)
  exact c513 h h27 h9 _x29 h25 h23 h19
theorem c10833 (_x11 : ¬ p false 1 6) (_x4 : ¬ p false 0 4) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x16 : ¬ p false 3 4) (_x36 : ¬ p true 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 5 6 := fun t => c537 h _x24 h3 _x31 t h2 h1
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h9 : ¬ p true 0 2 := fun t => c201 h _x24 t _x28 h8 h2 h1
  have h10 : ¬ p true 2 3 := fun t => c237 h h0 _x24 t _x28 h8 h2
  have h11 : ¬ p true 3 5 := fun t => c573 h h0 _x24 t _x31 h8 h2
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c1543 h h9 h10 _x34 _x36 _x26 h11 t h4)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c10548 h _x11 t h12 _x16 _x1 _x4 h5 _x20 _x7 _x12 _x6)
  have h15 : ¬ p true 3 6 := fun t => c581 h h0 _x24 t h8 _x31 h13
  have h16 : ¬ p false 3 6 := fun t => c738 h _x6 h7 h14 h6 _x12 t
  exact c18 h h16 h15
theorem c10834 (_x23 : p true 0 2) (_x25 : p true 0 4) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x12 : p false 2 3) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 5 6 := fun t => c537 h _x24 _x22 _x31 t _x41 _x37
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t _x23
  have h4 : ¬ p true 4 5 := fun t => c81 h _x24 _x23 _x28 _x31 t _x37
  exact c10547 h h4 h3 _x37 h0 _x22 _x25 h1 _x41 _x30 _x28 _x12 _x34 _x6 h2
theorem c10835 (_x24 : p true 0 3) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 3 4 := fun t => c736 h _x6 h2 _x17 t h0 h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p false 4 6 := fun t => c734 h _x6 h2 _x17 _x12 h0 t
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c537 h _x24 h6 _x31 t h8 h5
  have h10 : ¬ p false 0 4 := fun t => c10827 h t _x24 h3 _x30 h6 _x12 _x17 _x14 h0 _x6
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c10833 h t h10 _x24 _x31 h4 _x36 _x7 _x28 _x1 h7 _x12 _x34 _x6 h1)
  have h14 : ¬ p false 1 3 := fun t => c376 h _x6 h2 _x14 _x12 t h13
  have h15 : ¬ p true 0 2 := fun t => c10834 h t h12 _x24 _x31 h5 _x28 _x30 h6 h8 _x12 _x34 _x6 _x29
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c326 h _x6 h16 _x12 _x17 t h13
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c1283 h _x1 _x7 h14 h17 h10 h4 t h7)
  have h19 : ¬ p false 3 6 := fun t => c738 h _x6 h2 h18 h0 _x12 t
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 3 5 := fun t => c529 h h12 h6 _x31 t h20 h8
  have h22 : ¬ p true 4 5 := fun t => c533 h _x24 h6 _x31 t h8 h20
  exact c10547 h h22 h21 h5 h9 h6 h12 h11 h8 _x30 _x28 _x12 _x34 _x6 h1
theorem c10836 (_x25 : ¬ p true 0 4) (_x36 : ¬ p true 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h4 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10832 h t _x36 _x7 _x28 _x1 _x34 _x27 _x29)
  have h7 : ¬ p true 0 3 := fun t => c10835 h t h6 _x36 _x7 _x28 h5 _x1 h3 h2 h1 _x34 h0 _x29
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : ¬ p false 3 4 := fun t => c736 h h0 h10 h2 t h8 h11
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 4 6 := fun t => c734 h h0 h10 h2 h3 h8 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h17 : ¬ p false 5 6 := fun t => c706 h h0 h16 h8 h3 h2 t
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c10553 h _x1 h17 h4 _x7 h3 t h8 _x27 _x29
  have h20 : ¬ p true 2 3 := fun t => c745 h h6 _x28 t h13 h15 h18
  exact c937 h h7 _x25 h9 _x27 h20 _x34 h19 _x36
theorem c10837 (_x21 : p false 5 6) (_x3 : p false 0 3) (_x36 : ¬ p true 2 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : ¬ p false 4 5 := fun t => c694 h _x6 _x3 _x17 t _x13 h0
  have h2 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 h0
  have h3 : ¬ p false 4 6 := fun t => c734 h _x6 _x5 _x17 _x12 _x13 t
  have h4 : ¬ p false 0 4 := fun t => c706 h _x6 t _x13 _x12 _x17 _x21
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c9939 h t _x36 _x6 _x7 h2 _x21 _x12 h4 _x14 _x3 _x1 _x17)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c7611 h h5 h4 h3 h2 _x14 _x12 _x5 _x3 h1 _x1 t _x21 _x6)
  exact c360 h _x5 _x3 _x12 h0 h5 h6
theorem c10838 (_x36 : ¬ p true 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h9 : ¬ p false 4 6 := fun t => c734 h h3 h6 h7 h8 h4 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : ¬ p false 3 4 := fun t => c736 h h3 h6 h7 t h4 h12
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10832 h t _x36 _x7 _x28 _x1 _x34 _x27 _x29)
  have h16 : ¬ p true 0 3 := fun t => c10835 h t h15 _x36 _x7 _x28 h1 _x1 h8 h7 h11 _x34 h3 _x29
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c694 h h3 h17 h7 t h4 h12
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c10836 h t _x36 _x7 _x28 _x1 _x34 _x27 _x29)
  have h20 : ¬ p false 5 6 := fun t => c10837 h t h17 _x36 _x7 _x1 h8 h7 h11 h4 h3 h6
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h22 : ¬ p true 0 2 := fun t => c437 h h19 t _x28 h15 h21 h10
  have h23 : ¬ p true 3 6 := fun t => c535 h h19 h2 h15 h21 t h14
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h22)
  have h25 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h23)
  have h26 : ¬ p false 0 4 := fun t => c710 h h3 t h4 h11 h7 h25
  exact c10747 h _x7 h17 h3 h18 h24 h9 h26 h25 h13 h12 _x1 h7 h11
theorem c10839 (_x24 : p true 0 3) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 4 6 := fun t => c734 h _x6 h3 _x17 _x12 _x13 t
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c229 h t _x24 _x29 _x28 _x36 h5
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c706 h _x6 h7 _x13 _x12 _x17 t
  have h9 : ¬ p false 3 6 := fun t => c710 h _x6 h7 _x13 _x14 _x17 t
  have h10 : ¬ p false 2 6 := fun t => c10827 h h7 _x24 t h0 h1 _x12 _x17 _x14 _x13 _x6
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c1372 h _x1 _x7 _x9 t h10 h9 h4 h8)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c1382 h _x1 _x7 t _x9 h10 h9 h4 h8)
  exact c136 h h3 h7 _x13 _x12 h12 h11
theorem c10840 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c706 h _x6 _x4 _x13 _x12 _x17 t
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 4 := fun t => c736 h _x6 h3 _x17 t _x13 _x15
  have h5 : ¬ p false 4 5 := fun t => c724 h _x6 _x4 t _x17 _x12 _x15
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  exact c789 h _x29 _x28 _x36 h1 h7 h6
theorem c10841 (_x4 : p false 0 4) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c734 h _x6 h1 _x17 _x12 _x13 t
  have h3 : ¬ p false 5 6 := fun t => c706 h _x6 _x4 _x13 _x12 _x17 t
  have h4 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 _x13 _x14 _x17 t
  have h5 : ¬ p false 2 6 := fun t => c10840 h t _x4 _x36 _x28 _x12 _x17 _x13 _x6 _x29
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c1372 h _x1 _x7 _x9 t h5 h4 h2 h3)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c1382 h _x1 _x7 t _x9 h5 h4 h2 h3)
  exact c136 h h1 _x4 _x13 _x12 h7 h6
theorem c10842 (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c736 h _x6 h4 _x17 t _x13 _x15
  have h6 : ¬ p false 4 5 := fun t => c694 h _x6 _x3 _x17 t _x13 _x15
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : ¬ p true 0 2 := fun t => c161 h t h1 _x29 h7 h2 _x36
  have h9 : ¬ p true 3 6 := fun t => c151 h h0 h1 _x28 _x36 t h7
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  exact c10747 h _x7 _x3 _x6 h6 h10 _x20 _x4 h11 h5 _x15 _x1 _x17 _x14
theorem c10843 (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c682 h _x6 _x3 t _x13 _x14 _x21
  have h6 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 _x12 _x13 t _x21
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h8 : ¬ p true 0 2 := fun t => c161 h t h1 _x29 h7 h2 _x36
  have h9 : ¬ p true 3 6 := fun t => c151 h h0 h1 _x28 _x36 t h7
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c10548 h t h6 h10 h5 _x1 _x4 _x21 _x20 _x7 _x12 _x6)
  have h13 : ¬ p false 1 5 := fun t => c328 h h4 h10 _x12 h11 h12 t
  exact c7611 h h12 _x4 _x20 h5 _x14 _x12 h4 _x3 h6 _x1 h13 _x21 _x6
theorem c10844 (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h8 : ¬ p false 4 6 := fun t => c734 h h2 h5 h6 h7 h3 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c10838 h t _x7 _x28 _x1 _x34 _x27 _x29)
  have h12 : ¬ p true 0 3 := fun t => c10839 h t h11 _x7 _x28 h0 _x1 h7 h6 h10 h3 h2 _x29
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c10841 h t h11 _x7 _x28 h0 _x1 h7 h6 h10 h3 h2 _x29
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p false 2 6 := fun t => c10842 h t h14 h13 h11 _x7 _x28 _x1 h8 h6 h10 h3 h2 _x29
  have h17 : ¬ p false 5 6 := fun t => c10843 h t h14 h13 h11 _x7 _x28 _x1 h8 h7 h10 h3 h2 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 4 5 := fun t => c393 h h15 h1 _x28 h11 h18 t
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p false 3 6 := fun t => c738 h h2 h5 h20 h3 h7 t
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c1372 h _x1 _x7 h0 t h16 h21 h8 h17)
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c1382 h _x1 _x7 t h0 h16 h21 h8 h17)
  have h25 : ¬ p true 0 2 := fun t => c193 h h15 t _x28 _x29 h22 h9
  have h26 : ¬ p false 0 2 := fun t => c96 h h13 t h3 h20 h23 h24
  exact c2 h h26 h25
theorem c10845 (_x4 : p false 0 4) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h4 t h0 h5
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h13 : ¬ p false 5 6 := fun t => c706 h h3 _x4 h0 h11 h4 t
  have h14 : ¬ p false 3 6 := fun t => c710 h h3 _x4 h0 h12 h4 t
  have h15 : ¬ p true 0 3 := fun t => c10827 h _x4 t h5 h9 h10 h11 h4 h12 h0 h3
  have h16 : ¬ p false 4 5 := fun t => c724 h h3 _x4 t h4 h11 h5
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h20 : ¬ p true 2 5 := fun t => c775 h h9 _x28 t h17 h18 h7
  have h21 : ¬ p true 2 3 := fun t => c753 h h9 _x28 t h18 h17 h19
  have h22 : ¬ p true 0 4 := fun t => c513 h t h10 _x29 h18 h17 h19
  exact c937 h h15 h22 h1 _x27 h21 _x34 h20 _x36
theorem c10846 (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x28 : p true 1 2) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 2 3 := fun t => c237 h _x25 _x24 t _x28 _x32 _x41
  have h1 : ¬ p true 0 2 := fun t => c201 h _x24 t _x28 _x32 _x41 _x37
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10828 h _x32 _x42 _x25 _x24 t _x37 _x36 _x28 _x22 _x41 _x34 _x26)
  have h3 : ¬ p true 4 5 := fun t => c533 h _x24 _x22 h2 t _x41 _x39
  have h4 : ¬ p true 3 5 := fun t => c529 h _x25 _x22 h2 t _x39 _x41
  exact c1543 h h1 h0 _x34 _x36 _x26 h4 h3 _x42
theorem c10847 (_x24 : p true 0 3) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x7 : p false 1 2) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 3 4 := fun t => c736 h _x6 h2 _x17 t h0 h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 1 3 := fun t => c378 h _x6 h2 _x17 t _x7 h3
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 0 2 := fun t => c201 h _x24 t _x28 _x32 _x41 h5
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c10755 h t h6 _x7 h9 h4 _x1 _x17 _x14 h0 _x6 h2
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c10846 h t h11 _x24 _x25 h5 _x36 _x32 _x28 h7 _x41 _x34 h1)
  have h13 : ¬ p true 1 5 := fun t => c557 h _x25 _x24 _x29 t h12 _x41
  have h14 : ¬ p true 3 5 := fun t => c525 h _x24 h7 _x30 _x41 h12 t
  exact c10830 h _x32 h14 h12 _x25 _x24 h13 h5 _x36 _x28 _x41 _x34 _x29
theorem c10848 (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10844 h t _x28 _x1 _x34 _x27 _x29)
  have h6 : ¬ p false 1 6 := fun t => c380 h h1 h3 h4 h0 h5 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : ¬ p false 4 6 := fun t => c734 h h1 h3 h4 h0 h10 t
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p false 3 4 := fun t => c736 h h1 h3 h4 t h10 h14
  have h16 : ¬ p false 1 3 := fun t => c378 h h1 h3 h4 t h5 h14
  have h17 : ¬ p false 0 4 := fun t => c10845 h t _x36 _x28 _x1 _x34 _x27 _x29
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 0 3 := fun t => c10847 h t h18 _x36 h7 h5 _x28 h9 _x1 h12 h4 h13 _x34 h1 _x29
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c362 h h1 h20 h4 t h5 h14
  have h22 : ¬ p false 4 5 := fun t => c694 h h1 h20 h4 t h10 h14
  exact c1268 h _x1 h16 h21 h6 h17 h15 h22 h11
theorem c10849 (_x4 : p false 0 4) (_x36 : p true 2 6) (_x7 : p false 1 2) (_x28 : p true 1 2) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c734 h _x6 h2 _x17 _x12 _x13 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 5 6 := fun t => c706 h _x6 _x4 _x13 _x12 _x17 t
  have h6 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 _x13 _x14 _x17 t
  have h7 : ¬ p false 1 3 := fun t => c134 h h2 _x4 _x13 _x7 t _x17
  have h8 : ¬ p false 2 6 := fun t => c10840 h t _x4 _x36 _x28 _x12 _x17 _x13 _x6 _x29
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c1367 h _x1 h7 _x9 t h8 h6 h3 h5)
  have h10 : ¬ p false 3 4 := fun t => c140 h h2 _x4 t _x12 _x7 h9
  have h11 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 h9 _x7 _x13
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  exact c153 h h13 h0 _x28 _x36 h4 h12
theorem c10850 (_x15 : p false 2 6) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h1 : ¬ p false 1 3 := fun t => c378 h _x6 _x5 _x17 t _x7 _x15
  have h2 : ¬ p false 1 5 := fun t => c362 h _x6 _x3 _x17 t _x7 _x15
  have h3 : ¬ p false 4 5 := fun t => c694 h _x6 _x3 _x17 t _x13 _x15
  exact c1268 h _x1 h1 h2 _x11 _x4 h0 h3 _x20
theorem c10851 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x7 : p false 1 2) (_x28 : p true 1 2) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p false 3 6 := fun t => c732 h _x6 _x5 _x14 _x13 _x16 t
  have h2 : ¬ p false 5 6 := fun t => c682 h _x6 _x3 _x16 _x13 _x14 t
  have h3 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 _x16 _x13 _x7 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c1367 h _x1 t _x9 h3 _x15 h1 _x20 h2)
  have h6 : ¬ p true 4 5 := fun t => c393 h _x25 h0 _x28 _x36 h4 t
  have h7 : ¬ p false 4 5 := fun t => c106 h _x5 _x3 h5 _x7 _x13 t
  exact c19 h h7 h6
theorem c10852 (_x18 : p false 3 6) (_x7 : p false 1 2) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x16 : ¬ p false 3 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c10755 h _x18 t _x7 _x2 _x16 _x1 _x17 _x14 _x13 _x6 _x5)
  exact c374 h _x6 _x5 _x14 _x7 h0 _x18
theorem c10853 (_x28 : p true 1 2) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h8 : ¬ p false 4 6 := fun t => c734 h h2 h5 h6 h7 h3 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c10844 h t _x28 _x1 _x34 _x27 _x29)
  have h12 : ¬ p false 1 6 := fun t => c380 h h2 h5 h6 h7 h11 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c10848 h t _x28 _x1 _x34 _x27 _x29)
  have h14 : ¬ p false 0 4 := fun t => c10849 h t h13 h11 _x28 h0 _x1 h7 h6 h10 h3 h2 _x29
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c229 h h15 t _x29 _x28 h13 h9
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c10850 h t h17 h14 h12 h11 _x1 h8 h6 h3 h2 h5
  have h19 : ¬ p false 3 4 := fun t => c10851 h t h18 h17 h15 h13 h11 _x28 h0 _x1 h8 h10 h3 h2 h5
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p true 0 2 := fun t => c161 h t h1 _x29 h20 h9 h13
  have h22 : ¬ p true 3 6 := fun t => c151 h h15 h1 _x28 h13 t h20
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h22)
  exact c10852 h h24 h11 h5 h23 h19 _x1 h6 h10 h3 h2
theorem c10854 (_x4 : p false 0 4) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h4 t h0 h5
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h9 : ¬ p true 1 2 := fun t => c10853 h t _x1 _x34 _x27 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c380 h h3 h2 h4 h8 h10 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h17 : ¬ p false 5 6 := fun t => c706 h h3 _x4 h0 h8 h4 t
  have h18 : ¬ p false 3 6 := fun t => c710 h h3 _x4 h0 h16 h4 t
  have h19 : ¬ p false 4 5 := fun t => c724 h h3 _x4 t h4 h8 h5
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c2306 h h1 t h12 h9 _x34 _x27 h14 _x36 h7 h21 h22 h20)
  exact c513 h h23 h15 _x29 h21 h20 h22
theorem c10855 (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x8 : ¬ p false 1 3) (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 5 := fun t => c738 h _x6 _x5 t _x13 _x12 _x18
  have h1 : ¬ p false 1 5 := fun t => c370 h _x6 _x5 t _x7 _x12 _x18
  exact c1268 h _x1 _x8 h1 _x11 _x4 _x16 h0 _x20
theorem c10856 (_x23 : p true 0 2) (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x12 : p false 2 3) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 3 5 := fun t => c5792 h _x12 _x29 t _x23
  have h2 : ¬ p true 2 3 := fun t => c209 h _x25 _x23 t _x39 _x32 _x30
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c1538 h _x28 h2 _x34 _x36 h0 h1 t _x42)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c1540 h _x28 h2 _x34 _x36 h0 t h1 _x42)
  exact c533 h _x24 _x22 h4 h3 _x41 _x39
theorem c10857 (_x31 : ¬ p true 1 5) (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c7997 h t _x31 _x25 _x42 _x36 _x22 _x23 _x26 _x39 _x28 h0 _x6)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1550 h _x23 _x28 _x34 _x36 _x26 _x31 t _x42)
  exact c545 h _x24 _x22 _x32 _x41 h1 h2
theorem c10858 (_x23 : ¬ p true 0 2) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10857 h t _x23 _x42 _x39 _x24 _x25 _x36 _x32 _x28 _x22 _x41 _x34 _x6 _x26)
  have h1 : ¬ p true 4 5 := fun t => c533 h _x24 _x22 h0 t _x41 _x39
  have h2 : ¬ p true 3 5 := fun t => c529 h _x25 _x22 h0 t _x39 _x41
  exact c1548 h _x23 _x28 _x34 _x36 _x26 h2 h1 _x42
theorem c10859 (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x12 : p false 2 3) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 0 2 := fun t => c10856 h t _x42 _x39 _x24 _x25 _x36 _x32 _x28 _x30 _x22 _x41 _x12 _x34 _x29
  exact c10858 h h1 _x42 h0 _x39 _x24 _x25 _x36 _x32 _x28 _x22 _x41 _x34 _x6
theorem c10860 (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : ¬ p true 1 2 := fun t => c10853 h t _x1 _x34 _x27 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c380 h h1 h3 h4 h0 h6 t
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p false 4 6 := fun t => c734 h h1 h3 h4 h0 h12 t
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h16 : ¬ p false 3 4 := fun t => c736 h h1 h3 h4 t h12 h15
  have h17 : ¬ p false 1 3 := fun t => c378 h h1 h3 h4 t h6 h15
  have h18 : ¬ p false 0 4 := fun t => c10854 h t _x36 _x1 _x34 _x27 _x29
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p false 0 3 := fun t => c10850 h h15 t h18 h7 h6 _x1 h13 h4 h12 h1 h3
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p false 3 6 := fun t => c10855 h t h18 h17 h16 h7 h6 _x1 h13 h0 h12 h1 h3
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c10859 h t h23 h21 h19 _x36 h8 h5 h10 h11 h14 h0 _x34 h1 _x29)
  have h25 : ¬ p true 1 5 := fun t => c585 h h19 h21 h23 h24 t h10
  have h26 : ¬ p true 3 5 := fun t => c509 h h19 h11 _x29 t h24 h14
  have h27 : ¬ p true 4 5 := fun t => c513 h h19 h11 _x29 h23 h24 t
  have h28 : p true 0 2 := Classical.byContradiction (fun t => c10759 h h27 h25 h19 h5 t h23 _x36 h14 h11 _x34 h1 _x29)
  have h29 : p true 2 3 := Classical.byContradiction (fun t => c1541 h h5 t _x34 _x36 h2 h25 h26 h27)
  exact c209 h h19 h28 h29 h23 h8 h10
theorem c10861 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 h0 _x14 _x17 t
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h1 t)
  have h3 : ¬ p false 5 6 := fun t => c706 h _x6 _x4 h0 _x12 _x17 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h8 : ¬ p false 1 6 := fun t => c380 h _x6 h6 _x17 _x12 h7 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c734 h _x6 h6 _x17 _x12 h0 t
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c736 h _x6 h6 _x17 t h0 _x15
  have h13 : ¬ p false 4 5 := fun t => c724 h _x6 _x4 t _x17 _x12 _x15
  have h14 : ¬ p true 0 3 := fun t => c10827 h _x4 t _x15 _x30 _x22 _x12 _x17 _x14 h0 _x6
  have h15 : ¬ p false 1 5 := fun t => c10756 h t _x4 h7 h2 _x15 _x30 _x22 _x17 h0 _x6
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h19 : ¬ p true 2 5 := fun t => c821 h _x30 _x29 h2 _x36 t h17
  have h20 : ¬ p true 2 3 := fun t => c799 h h18 _x29 t _x36 h11 h17
  have h21 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 h2 h4 h17
  exact c3197 h h21 h14 h20 _x28 h16 h4 h9 _x34 h17 h11 h19 _x29
theorem c10862 (_x4 : p false 0 4) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : ¬ p false 1 6 := fun t => c380 h _x6 h1 _x17 _x12 h2 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 4 6 := fun t => c734 h _x6 h1 _x17 _x12 h7 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p false 5 6 := fun t => c706 h _x6 _x4 h7 _x12 _x17 t
  have h11 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 h7 _x14 _x17 t
  have h12 : ¬ p false 1 3 := fun t => c134 h h1 _x4 h7 h2 t _x17
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h14 : ¬ p false 2 6 := fun t => c10861 h t _x4 _x36 _x28 h5 h6 _x12 _x17 _x14 _x34 _x6 _x29
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c1367 h _x1 h12 _x9 t h14 h11 h8 h10)
  have h16 : ¬ p false 3 4 := fun t => c140 h h1 _x4 t _x12 h2 h15
  have h17 : ¬ p false 0 3 := fun t => c126 h _x4 t _x17 h15 h2 h7
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h20 : ¬ p true 0 2 := fun t => c161 h t h6 _x29 h18 h9 _x36
  have h21 : ¬ p true 2 3 := fun t => c175 h h19 h6 h5 h9 _x36 t
  have h22 : ¬ p true 1 5 := fun t => c537 h h19 h6 t h13 h9 h18
  have h23 : ¬ p true 3 5 := fun t => c525 h h19 h6 h5 h9 h13 t
  have h24 : ¬ p true 4 5 := fun t => c549 h h19 h6 h4 h13 t h18
  exact c1561 h h20 _x28 h21 _x34 h0 h22 h23 h24
theorem c10863 (_x31 : ¬ p true 1 5) (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c6452 h _x28 h0 _x31 _x25 _x42 t _x39 _x33 _x22 _x23 _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1560 h _x23 _x28 _x33 _x34 h0 _x31 t _x42)
  exact c545 h _x24 _x22 _x32 _x41 h1 h2
theorem c10864 (_x42 : ¬ p true 5 6) (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10863 h t _x42 _x39 _x23 _x24 _x33 _x25 _x32 _x28 _x22 _x41 _x34 _x29)
  have h2 : ¬ p true 4 5 := fun t => c533 h _x24 _x22 h1 t _x41 _x39
  have h3 : ¬ p true 3 5 := fun t => c529 h _x25 _x22 h1 t _x39 _x41
  exact c1558 h _x23 _x28 _x33 _x34 h0 h3 h2 _x42
theorem c10865 (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x36 : p true 2 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c734 h _x6 h2 _x17 _x12 h0 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : ¬ p true 2 3 := fun t => c157 h h6 h5 _x29 t _x36 h4
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h9 : ¬ p false 1 6 := fun t => c380 h _x6 h2 _x17 _x12 h8 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c736 h _x6 h2 _x17 t h0 _x15
  have h12 : ¬ p false 1 3 := fun t => c378 h _x6 h2 _x17 t h8 _x15
  have h13 : ¬ p false 0 3 := fun t => c10850 h _x15 t _x4 h9 h8 _x1 h3 _x17 h0 _x6 h2
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : ¬ p false 3 6 := fun t => c10855 h t _x4 h12 h11 h9 h8 _x1 h3 _x12 h0 _x6 h2
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h17 : ¬ p true 0 2 := fun t => c161 h t h5 _x29 h14 h4 _x36
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c10864 h t h18 h17 h16 h7 h6 h10 _x28 h5 h4 _x34 _x29)
  have h20 : ¬ p true 4 5 := fun t => c513 h h6 h5 _x29 h18 h19 t
  exact c10590 h h20 h7 h4 _x28 h17 _x17 h19 h14 _x15 h5 _x30 _x34 _x6 h1
theorem c10866 (_x16 : p false 3 4) (_x23 : ¬ p true 0 2) (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x25 : p true 0 4) (_x28 : ¬ p true 1 2) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c732 h _x6 h3 _x14 h1 _x16 t
  have h5 : ¬ p false 5 6 := fun t => c634 h _x6 h0 h1 _x16 _x17 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h8 : ¬ p true 3 5 := fun t => c509 h _x25 _x22 _x29 t h7 _x41
  have h9 : ¬ p true 4 5 := fun t => c513 h _x25 _x22 _x29 h6 h7 t
  have h10 : ¬ p true 1 5 := fun t => c557 h _x25 _x24 _x29 t h7 _x41
  exact c1561 h _x23 _x28 _x33 _x34 h2 h10 h8 h9
theorem c10867 (_x24 : p true 0 3) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 2 3 := fun t => c157 h _x25 h0 _x29 t _x36 _x41
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t _x28)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 0 2 := fun t => c225 h _x24 t _x36 _x41 _x30 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c10866 h t h6 _x24 h1 _x25 _x28 h0 _x41 _x17 _x14 _x34 _x6 _x29
  have h9 : ¬ p false 3 6 := fun t => c10852 h t h2 h5 h7 h8 _x1 _x17 _x14 h3 _x6
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c10864 h t h10 h6 _x24 h1 _x25 _x32 _x28 h0 _x41 _x34 _x29)
  have h12 : ¬ p true 3 5 := fun t => c509 h _x25 h0 _x29 t h11 _x41
  have h13 : ¬ p true 4 5 := fun t => c513 h _x25 h0 _x29 h10 h11 t
  have h14 : ¬ p true 1 5 := fun t => c557 h _x25 _x24 _x29 t h11 _x41
  exact c1561 h h6 _x28 h1 _x34 h4 h14 h12 h13
theorem c10868 (_x16 : p false 3 4) (_x3 : p false 0 3) (_x15 : ¬ p false 2 6) (_x25 : p true 0 4) (_x7 : p false 1 2) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c732 h _x6 h2 _x14 _x13 _x16 t
  have h4 : ¬ p false 5 6 := fun t => c682 h _x6 _x3 _x16 _x13 _x14 t
  have h5 : ¬ p false 1 5 := fun t => c124 h h2 _x3 _x16 _x13 _x7 t
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c1367 h _x1 t _x9 h5 _x15 h3 _x20 h4)
  have h9 : ¬ p true 4 5 := fun t => c513 h _x25 h0 _x29 h6 h7 t
  have h10 : ¬ p false 4 5 := fun t => c106 h h2 _x3 h8 _x7 _x13 t
  exact c19 h h10 h9
theorem c10869 (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c346 h _x6 _x3 t _x7 _x14 _x21
  have h1 : ¬ p false 1 5 := fun t => c354 h _x6 _x3 _x12 _x7 t _x21
  have h2 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 _x12 _x13 t _x21
  exact c1268 h _x1 h0 h1 _x11 _x4 _x16 h2 _x20
theorem c10870 (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h6 : ¬ p false 4 6 := fun t => c734 h h0 h3 h4 h5 h1 t
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 1 4 := fun t => c10826 h t _x1 _x34 _x27 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c10853 h t _x1 _x34 _x27 _x29
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c380 h h0 h3 h4 h5 h13 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c10860 h t _x1 _x34 _x27 _x29)
  have h17 : ¬ p false 0 4 := fun t => c10862 h t h16 h12 h10 _x1 h5 h4 h8 _x34 h0 _x29
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 2 3 := fun t => c157 h h18 h9 _x29 t h16 h7
  have h20 : ¬ p false 2 6 := fun t => c10865 h t h17 h16 h12 h11 _x1 h5 h4 _x34 h0 _x29
  have h21 : ¬ p true 0 3 := fun t => c10867 h t h18 h16 h15 h12 h11 _x1 h7 h4 h8 _x34 h0 _x29
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : ¬ p false 3 4 := fun t => c10868 h t h22 h20 h18 h13 h10 _x1 h6 h8 h1 h0 _x29
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h25 : ¬ p true 0 2 := fun t => c161 h t h9 _x29 h24 h7 h16
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h25)
  have h27 : ¬ p false 3 6 := fun t => c10852 h t h13 h3 h26 h23 _x1 h4 h8 h1 h0
  have h28 : p true 3 6 := Classical.byContradiction (fun t => c18 h h27 t)
  have h29 : ¬ p false 5 6 := fun t => c10869 h t h23 h22 h17 h14 h13 _x1 h6 h5 h8 h1 h0
  have h30 : p true 5 6 := Classical.byContradiction (fun t => c21 h h29 t)
  have h31 : ¬ p true 3 5 := fun t => c509 h h18 h9 _x29 t h30 h7
  have h32 : ¬ p true 4 5 := fun t => c513 h h18 h9 _x29 h28 h30 t
  have h33 : ¬ p true 1 5 := fun t => c535 h h18 h9 t h30 h28 h24
  exact c1561 h h25 h12 h19 _x34 h2 h33 h31 h32
theorem c10871 (_x4 : p false 0 4) (_x32 : p true 1 6) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 3 4 := fun t => c736 h _x6 h2 _x17 t h0 h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 4 6 := fun t => c734 h _x6 h2 _x17 _x12 h0 t
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c706 h _x6 _x4 h0 _x12 _x17 t
  have h9 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 h0 _x14 _x17 t
  have h10 : ¬ p false 4 5 := fun t => c724 h _x6 _x4 t _x17 _x12 h3
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h14 : ¬ p true 2 3 := fun t => c753 h _x30 _x28 t h12 h11 h13
  have h15 : ¬ p true 2 5 := fun t => c775 h _x30 _x28 t h11 h12 h5
  exact c3251 h h14 h11 _x29 _x32 h12 h5 _x31 _x34 h13 _x36 h7 h15
theorem c10872 (_x19 : p false 4 5) (_x25 : p true 0 4) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 1 6 := fun t => c298 h h1 _x1 t h2 _x12 _x17
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c290 h _x6 _x1 t _x17 _x12 h2
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 1 4 := fun t => c46 h h1 _x1 t h7 _x12 _x17
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c734 h _x6 h1 _x17 _x12 h7 t
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p false 3 6 := fun t => c738 h _x6 h1 _x19 h7 _x12 t
  have h13 : ¬ p true 2 3 := fun t => c10778 h _x19 _x25 _x28 h2 h11 _x1 t _x17 h7 _x6 h1
  have h14 : ¬ p false 0 3 := fun t => c694 h _x6 t _x17 _x19 h7 h2
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : ¬ p true 0 2 := fun t => c193 h _x25 t _x28 _x29 h15 h11
  have h18 : ¬ p true 5 6 := fun t => c585 h _x25 h16 h15 t h6 h9
  have h19 : ¬ p true 3 5 := fun t => c573 h _x25 h16 t h6 h4 h11
  have h20 : ¬ p true 4 5 := fun t => c581 h _x25 h16 h15 h4 h6 t
  exact c1543 h h17 h13 _x34 _x36 h0 h19 h20 h18
theorem c10873 (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x34 : ¬ p true 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 4 := fun t => c46 h h2 _x1 t h0 _x12 _x17
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 4 6 := fun t => c734 h _x6 h2 _x17 _x12 h0 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 1 5 := fun t => c290 h _x6 _x1 t _x17 _x12 h7
  have h9 : ¬ p false 1 3 := fun t => c278 h _x6 _x1 t _x17 _x14 h7
  have h10 : ¬ p false 3 4 := fun t => c736 h _x6 h2 _x17 t h0 h7
  have h11 : ¬ p false 1 6 := fun t => c298 h h2 _x1 t h7 _x12 _x17
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : ¬ p false 0 4 := fun t => c10871 h t h14 h12 _x36 _x28 h4 _x12 _x17 _x14 _x34 _x6 _x29
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p false 4 5 := fun t => c10872 h t h16 _x36 _x28 _x1 _x12 _x17 _x34 _x6 _x29
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c1263 h t h9 h8 h11 h15 h10 h17 h5)
  have h20 : ¬ p false 3 6 := fun t => c266 h _x6 _x1 h19 _x14 _x17 t
  have h21 : ¬ p false 5 6 := fun t => c262 h _x6 _x1 h19 _x12 _x17 t
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : ¬ p true 2 3 := fun t => c751 h h12 _x28 t h22 h6 h18
  have h25 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t h18 h6 h22
  exact c3251 h h24 h23 _x29 h14 h22 h13 h12 _x34 h18 _x36 h6 h25
theorem c10874 (_x4 : p false 0 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 1 4 := fun t => c46 h h1 _x1 t _x13 _x12 _x17
  have h3 : ¬ p false 4 6 := fun t => c734 h _x6 h1 _x17 _x12 _x13 t
  have h4 : ¬ p false 5 6 := fun t => c706 h _x6 _x4 _x13 _x12 _x17 t
  have h5 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 _x13 _x14 _x17 t
  have h6 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t _x17 _x14 _x13
  have h7 : ¬ p false 1 5 := fun t => c62 h _x4 _x1 t _x17 _x12 _x13
  have h8 : ¬ p false 2 6 := fun t => c10840 h t _x4 _x36 _x28 _x12 _x17 _x13 _x6 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c1362 h t h6 h2 h7 h8 h5 h3 h4)
  have h11 : ¬ p false 3 4 := fun t => c26 h h1 _x1 h10 _x13 t _x17
  have h12 : ¬ p false 4 5 := fun t => c24 h _x4 _x1 h10 _x12 _x17 t
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  exact c789 h _x29 _x28 _x36 h9 h14 h13
theorem c10875 (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c732 h _x6 _x5 _x14 _x13 _x16 t
  have h1 : ¬ p false 1 3 := fun t => c38 h _x5 _x1 t _x16 _x13 _x14
  have h2 : ¬ p false 2 6 := fun t => c736 h _x6 _x5 _x17 _x16 _x13 t
  have h3 : ¬ p false 5 6 := fun t => c682 h _x6 _x3 _x16 _x13 _x14 t
  have h4 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t _x14 _x13 _x16
  exact c1362 h _x7 h1 _x9 h4 h2 h0 _x20 h3
theorem c10876 (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c734 h _x6 _x5 _x17 _x12 _x13 t
  have h1 : ¬ p false 1 4 := fun t => c46 h _x5 _x1 t _x13 _x12 _x17
  have h2 : ¬ p false 3 4 := fun t => c10875 h t _x7 _x3 h1 _x1 h0 _x17 _x14 _x13 _x6 _x5
  have h3 : ¬ p false 1 5 := fun t => c290 h _x6 _x1 t _x17 _x12 _x15
  have h4 : ¬ p false 1 3 := fun t => c278 h _x6 _x1 t _x17 _x14 _x15
  have h5 : ¬ p false 1 6 := fun t => c298 h _x5 _x1 t _x15 _x12 _x17
  have h6 : ¬ p false 4 5 := fun t => c694 h _x6 _x3 _x17 t _x13 _x15
  exact c1263 h _x7 h4 h3 h5 _x4 h2 h6 h0
theorem c10877 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x7 : ¬ p false 1 2) (_x4 : ¬ p false 0 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x1 : p false 0 1) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 5 := fun t => c286 h _x6 _x1 t _x14 _x12 _x18
  have h4 : ¬ p false 1 6 := fun t => c302 h h2 _x1 t _x18 _x12 _x14
  have h5 : ¬ p false 4 5 := fun t => c738 h _x6 h2 t _x13 _x12 _x18
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c1263 h _x7 t h3 h4 _x4 _x16 h5 _x20)
  have h8 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 _x36 t h6 h0
  have h9 : ¬ p false 5 6 := fun t => c274 h _x6 _x1 h7 _x12 _x14 t
  exact c21 h h9 h8
theorem c10878 (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10870 h t _x34 _x27 _x29)
  have h6 : ¬ p false 1 4 := fun t => c46 h h3 h5 t h1 h0 h4
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 4 6 := fun t => c734 h h7 h3 h4 h0 h1 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c10873 h t _x28 h5 h0 h4 h10 _x34 h7 _x29)
  have h12 : ¬ p false 0 4 := fun t => c10874 h t h11 _x28 h5 h0 h4 h10 h1 h7 _x29
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c229 h h13 t _x29 _x28 h11 h9
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 3 4 := fun t => c10875 h t _x7 h15 h6 h5 h8 h4 h10 h1 h7 h3
  have h17 : ¬ p false 3 6 := fun t => c10877 h t h16 _x7 h12 h11 _x28 h5 h8 h0 h10 h1 h7 _x29
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c7884 h h5 h3 h10 h0 h18 h15 _x34 _x28 h1 h7 _x29 h6 t
  have h20 : ¬ p true 0 2 := fun t => c193 h h13 t _x28 _x29 h18 h9
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h22 : ¬ p true 0 1 := fun t => c151 h h13 t _x28 h11 h18 h21
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h25 : ¬ p false 4 5 := fun t => c670 h h7 h15 h0 h1 t h24
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c19 h h25 t)
  have h27 : ¬ p true 2 5 := fun t => c821 h h23 _x29 h18 h11 t h26
  have h28 : ¬ p true 1 5 := fun t => c779 h t _x28 h11 h18 h21 h26
  exact c1105 h h22 h20 h14 _x27 h28 h27 h19 _x42
theorem c10879 (_x7 : ¬ p false 1 2) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h6 : ¬ p false 4 6 := fun t => c734 h h0 h3 h4 h5 h1 t
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c10870 h t _x34 _x27 _x29)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c10873 h t _x28 h9 h5 h4 h8 _x34 h0 _x29)
  have h11 : ¬ p false 0 4 := fun t => c10874 h t h10 _x28 h9 h5 h4 h8 h1 h0 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c229 h h12 t _x29 _x28 h10 h7
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c46 h h3 h9 t h1 h5 h4
  have h16 : ¬ p false 3 4 := fun t => c10875 h t _x7 h14 h15 h9 h6 h4 h8 h1 h0 h3
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p false 2 6 := fun t => c10876 h t _x7 h14 h11 h9 h5 h4 h8 h1 h0 h3
  have h19 : ¬ p false 3 6 := fun t => c10877 h t h16 _x7 h11 h10 _x28 h9 h6 h5 h8 h1 h0 _x29
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c10878 h t _x7 _x28 _x34 _x27 _x29)
  have h21 : ¬ p true 4 5 := fun t => c789 h _x29 _x28 h10 h20 t h17
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  have h23 : ¬ p false 1 3 := fun t => c34 h h3 h9 t h5 h1 h22
  have h24 : ¬ p false 1 5 := fun t => c66 h h14 h9 t h22 h1 h5
  have h25 : ¬ p false 5 6 := fun t => c670 h h0 h14 h5 h1 h22 t
  exact c1362 h _x7 h23 h15 h24 h18 h19 h6 h25
theorem c10880 (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10870 h t _x34 _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h7 : ¬ p false 4 6 := fun t => c734 h h1 h4 h5 h6 h2 t
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c10873 h t _x28 h0 h6 h5 h9 _x34 h1 _x29)
  have h11 : ¬ p false 0 4 := fun t => c10874 h t h10 _x28 h0 h6 h5 h9 h2 h1 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c229 h h12 t _x29 _x28 h10 h8
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c10879 h t _x28 _x34 _x27 _x29)
  have h16 : ¬ p false 3 4 := fun t => c26 h h4 h0 h15 h2 t h5
  have h17 : ¬ p false 5 6 := fun t => c262 h h1 h0 h15 h6 h5 t
  have h18 : ¬ p false 4 5 := fun t => c28 h h14 h0 h15 h2 t h5
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  exact c789 h _x29 _x28 h10 h20 h21 h19
theorem c10881 (_x36 : ¬ p true 2 6) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10870 h t _x34 _x27 _x29)
  have h4 : ¬ p true 1 2 := fun t => c10880 h t _x34 _x27 _x29
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c262 h h2 h3 h5 h0 h1 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c26 h h10 h3 h5 h8 t h1
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h14 : ¬ p false 3 6 := fun t => c266 h h2 h3 h5 h13 h1 t
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p false 1 4 := fun t => c46 h h10 h3 t h8 h0 h1
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p false 4 6 := fun t => c734 h h2 h10 h1 h0 h8 t
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h21 : ¬ p false 1 5 := fun t => c290 h h2 h3 t h1 h0 h20
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h23 : ¬ p true 4 5 := fun t => c2290 h _x29 h22 h4 _x34 _x27 h17 _x36 h15 t h19 h7
  have h24 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h25 : ¬ p true 2 5 := fun t => c10606 h h23 h7 h12 h3 h16 h5 h0 t _x34 h2 _x29
  have h26 : ¬ p true 0 4 := fun t => c10787 h h24 t h22 h5 h19 h3 h1 h8 h2 _x29
  exact c10786 h h26 h25 h22 h15 h4 h12 _x36 h19 h3 _x34 _x27 h9
theorem c10882 (_x4 : p false 0 4) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10881 h t _x34 _x27 _x29)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c10870 h t _x34 _x27 _x29)
  have h5 : ¬ p true 1 2 := fun t => c10880 h t _x34 _x27 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : ¬ p false 5 6 := fun t => c262 h h3 h4 h6 h1 h2 t
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c26 h h11 h4 h6 h9 t h2
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h15 : ¬ p false 3 6 := fun t => c266 h h3 h4 h6 h14 h2 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : ¬ p false 1 6 := fun t => c380 h h3 h11 h2 h1 h6 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p false 1 4 := fun t => c46 h h11 h4 t h9 h1 h2
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p false 4 6 := fun t => c734 h h3 h11 h2 h1 h9 t
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h23 : ¬ p false 1 5 := fun t => c62 h _x4 h4 t h2 h1 h9
  have h24 : ¬ p false 4 5 := fun t => c24 h _x4 h4 h6 h1 h2 t
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h23 t)
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h27 : ¬ p true 2 5 := fun t => c809 h h25 _x29 h13 h22 h0 t
  have h28 : ¬ p true 2 3 := fun t => c799 h h25 _x29 t h0 h22 h26
  have h29 : ¬ p true 0 3 := fun t => c3192 h t h8 h5 h28 h25 h20 h16 _x34 h26 h22 h27 _x29
  have h30 : p true 0 4 := Classical.byContradiction (fun t => c3197 h t h29 h28 h5 h13 h8 h18 _x34 h26 h22 h27 _x29)
  have h31 : p true 0 1 := Classical.byContradiction (fun t => c951 h t h29 h10 _x27 h5 h28 _x34 h27)
  exact c535 h h30 h31 h25 h8 h16 h13
theorem c10883 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x36 : p true 2 6) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x28 : ¬ p true 1 2) (_x30 : p true 1 4) (_x34 : ¬ p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 2 3 := fun t => c241 h _x25 _x24 t _x36 _x32 _x30
  have h2 : ¬ p true 1 5 := fun t => c585 h _x25 _x24 _x39 _x42 t _x30
  have h3 : ¬ p true 4 5 := fun t => c561 h _x25 _x24 _x29 _x32 _x42 t
  have h4 : ¬ p true 3 5 := fun t => c577 h _x25 _x24 t _x42 _x32 _x30
  exact c1561 h _x23 _x28 h1 _x34 h0 h2 h4 h3
theorem c10884 (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10611 h t _x34 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10690 h t _x34 _x27 _x29)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c10808 h t _x34 _x27 _x29)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c10870 h t _x34 _x27 _x29)
  have h8 : ¬ p false 1 4 := fun t => c46 h h2 h7 t h3 h6 h5
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c10880 h t _x34 _x27 _x29
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c380 h h0 h2 h5 h6 h11 t
  have h13 : ¬ p false 3 6 := fun t => c266 h h0 h7 h11 h4 h5 t
  have h14 : ¬ p false 3 4 := fun t => c26 h h2 h7 h11 h3 t h5
  have h15 : ¬ p false 5 6 := fun t => c262 h h0 h7 h11 h6 h5 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c10881 h t _x34 _x27 _x29)
  have h21 : ¬ p false 0 4 := fun t => c10882 h t _x34 _x27 _x29
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h21 t)
  have h23 : ¬ p true 0 2 := fun t => c219 h h22 t h20 h16 _x29 h18
  have h24 : ¬ p true 0 3 := fun t => c10883 h t h23 h22 h20 h19 h17 h16 h10 h9 _x34 _x29
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h24)
  have h26 : ¬ p false 4 5 := fun t => c28 h h25 h7 h11 h3 t h5
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c19 h h26 t)
  have h28 : ¬ p true 2 5 := fun t => c821 h h9 _x29 h17 h20 t h27
  have h29 : ¬ p true 2 3 := fun t => c801 h h9 _x29 t h20 h19 h27
  have h30 : ¬ p true 0 1 := fun t => c513 h h22 t _x29 h17 h19 h27
  exact c951 h h30 h24 h1 _x27 h10 h29 _x34 h28
theorem c10885 (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c444 h _x5 _x2 _x13 _x9 t _x21
  have h1 : ¬ p false 3 6 := fun t => c636 h _x5 _x2 _x13 _x16 t _x21
  exact c1224 h _x1 _x7 _x10 h0 _x3 _x12 _x17 h1
theorem c10886 (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 1 5 := fun t => c492 h h4 _x5 t _x9 _x13 h5
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c63 h t h3 h7 h2 h1 _x34
  have h9 : ¬ p false 0 3 := fun t => c684 h _x5 t _x16 _x13 h5 h0
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 4 5 := fun t => c29 h h10 h3 _x28 _x34 t h2
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c10885 h t h9 _x16 h0 _x7 h6 _x9 _x17 _x1 _x12 _x13 _x5
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c93 h h10 h14 _x34 t h7 h2
  have h16 : ¬ p true 3 4 := fun t => c65 h h14 h3 h7 h2 t _x34
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c1848 h h8 h15 h16 h11 _x27 _x36 t _x42)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c1850 h h8 h15 h16 h11 _x27 t _x36 _x42)
  have h19 : ¬ p true 2 5 := fun t => c305 h h14 h3 h18 h17 h2 t
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c10642 h h5 h12 _x7 _x9 _x1 _x12 t _x17 h20 _x13 h4 _x5)
  exact c732 h h4 _x5 h20 _x13 _x16 h21
theorem c10887 (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 1 5 := fun t => c492 h h4 h3 t _x9 _x13 h5
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c63 h t h2 h7 h1 h0 _x34
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : ¬ p false 3 4 := fun t => c10886 h t _x42 _x7 _x9 _x17 _x1 _x12 _x36 _x28 _x13 _x34 _x27 h3
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c65 h t h2 h7 h1 h11 _x34
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c444 h h3 h13 _x13 _x9 t h9
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p false 4 5 := fun t => c10404 h h5 h14 h6 h13 _x1 h10 t _x9 _x7 _x12 _x13 h4 h3
  have h17 : ¬ p true 4 6 := fun t => c855 h h15 h7 h1 h0 _x34 t
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h19 : ¬ p true 0 3 := fun t => c67 h t h2 h7 h18 _x34 h0
  have h20 : ¬ p true 3 6 := fun t => c759 h h15 _x28 _x34 h18 h1 t
  exact c1137 h h12 h19 h8 _x26 _x36 h20 h17 _x42
theorem c10888 (_x35 : p true 2 5) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c29 h _x24 _x22 _x28 _x34 t _x38
  have h1 : ¬ p true 0 4 := fun t => c63 h t _x22 _x31 _x38 _x33 _x34
  have h2 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  have h3 : ¬ p true 1 6 := fun t => c307 h _x24 _x22 t _x42 _x35 _x33
  have h4 : ¬ p true 1 4 := fun t => c49 h _x24 _x22 t _x34 _x35 _x38
  have h5 : ¬ p true 3 4 := fun t => c61 h _x24 _x22 _x31 _x35 _x34 t
  exact c1851 h h1 h4 h5 h0 _x27 h3 _x36 h2
theorem c10889 (_x24 : p true 0 3) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 1 5 := fun t => c492 h h0 _x5 t _x9 _x13 h1
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 4 5 := fun t => c29 h _x24 h5 _x28 _x34 t h4
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 2 5 := fun t => c10888 h t _x24 _x42 h3 h4 h5 h6 _x36 _x28 _x34 _x27
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c10642 h h1 h8 _x7 _x9 _x1 _x12 t _x17 h10 _x13 h0 _x5)
  exact c732 h h0 _x5 h10 _x13 _x16 h11
theorem c10890 (_x40 : ¬ p true 4 5) (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 3 6 := fun t => c698 h h3 h0 t _x15 _x13 h4
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c757 h _x31 _x28 h1 t h6 _x42
  have h8 : ¬ p true 0 2 := fun t => c285 h t _x22 _x29 h6 _x42 _x35
  have h9 : ¬ p true 1 4 := fun t => c825 h t _x29 h6 _x42 _x35 h1
  exact c1038 h h8 _x24 h2 _x27 h9 h7 _x40 _x41
theorem c10891 (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c10887 h t _x7 h3 _x17 _x1 _x12 _x36 _x28 _x13 h1 _x27 h2)
  have h5 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h1 t h4 h0
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : ¬ p false 1 5 := fun t => c492 h h10 h9 t h3 _x13 h11
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c63 h t h8 h13 h0 h7 h1
  have h15 : ¬ p true 0 3 := fun t => c10889 h t _x16 h4 _x7 h3 _x17 _x1 _x12 _x36 _x28 _x13 h1 _x27 h9
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c688 h h9 h16 _x16 h6 h11 t
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c10890 h t h18 h15 h5 h4 h13 h8 h11 _x28 _x13 _x27 _x29)
  have h20 : ¬ p true 3 6 := fun t => c761 h _x29 _x28 h1 h19 h4 t
  have h21 : ¬ p true 0 2 := fun t => c45 h t h8 _x29 h0 h19 h1
  have h22 : ¬ p true 1 6 := fun t => c791 h t _x29 h7 h1 h19 h4
  exact c1141 h h21 h15 h14 h2 h22 _x36 h20 h5
theorem c10892 (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h9 : ¬ p false 1 5 := fun t => c492 h h6 h5 t h8 _x13 h7
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c63 h t h3 h10 h2 h0 h1
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c10887 h t _x7 h8 _x17 _x1 _x12 _x36 _x28 _x13 h1 _x27 h4)
  have h13 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h1 t h12 h2
  have h14 : ¬ p false 3 4 := fun t => c10891 h t _x7 _x17 _x1 _x12 _x36 _x28 _x13 _x27 _x29
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c65 h t h3 h10 h2 h15 h1
  have h17 : ¬ p true 3 6 := fun t => c757 h h10 _x28 h1 h15 t h12
  have h18 : ¬ p true 1 6 := fun t => c755 h t _x28 h1 h15 h2 h12
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c1141 h h16 t h11 h4 h18 _x36 h17 h13)
  have h22 : ¬ p false 4 5 := fun t => c10348 h h7 h14 t _x1 h19 h8 h20 _x7 _x12 _x13 h6 h5
  have h23 : ¬ p true 4 5 := fun t => c29 h h21 h3 _x28 h1 t h2
  exact c19 h h22 h23
theorem c10893 (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h9 : ¬ p false 1 5 := fun t => c492 h h4 h6 t h8 _x13 h2
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c63 h t h0 h10 h7 h1 h3
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c10892 h t _x17 _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h14 : ¬ p false 4 5 := fun t => c498 h h4 h6 t h8 h13 h2
  have h15 : ¬ p false 5 6 := fun t => c468 h h6 h12 h8 h13 h2 t
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : ¬ p true 3 6 := fun t => c761 h _x29 _x28 h3 h16 h17 t
  have h19 : ¬ p true 0 3 := fun t => c67 h t h0 h10 h16 h3 h1
  have h20 : ¬ p true 0 2 := fun t => c45 h t h0 _x29 h7 h16 h3
  have h21 : ¬ p true 1 6 := fun t => c791 h t _x29 h1 h3 h16 h17
  have h22 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h3 t h17 h7
  exact c1141 h h20 h19 h11 h5 h21 _x36 h18 h22
theorem c10894 (_x9 : p false 1 4) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 0 3 := fun t => c694 h h0 t _x17 _x19 _x13 _x15
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p false 3 4 := fun t => c736 h h0 h2 _x17 t _x13 _x15
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p false 1 5 := fun t => c492 h h0 h2 t _x9 _x13 _x15
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c61 h _x24 h5 h8 t _x34 h4
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c496 h h0 h2 h10 _x13 _x9 t
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c10693 h _x15 t h1 _x7 h11 _x9 _x1 _x12 _x17 _x13 h0 h2)
  have h14 : ¬ p false 0 2 := fun t => c10404 h _x15 h11 h7 t _x1 h3 _x19 _x9 _x7 _x12 _x13 h0 h2
  have h15 : ¬ p true 4 6 := fun t => c187 h _x24 h5 h12 t _x34 h6
  have h16 : ¬ p false 0 4 := fun t => c710 h h0 t _x13 h10 _x17 h13
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c10691 h t h15 _x9 h5 h6 _x17 h10 _x13 _x27 _x26)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  exact c199 h h19 h17 _x28 h12 h18 h4
theorem c10895 (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c712 h _x5 _x4 _x13 _x15 t _x17
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c1235 h _x1 _x7 _x9 t _x3 _x12 _x16 h0)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1230 h _x1 _x7 _x9 t _x3 _x12 _x16 h0)
  exact c480 h _x5 _x4 _x13 _x15 h2 h1
theorem c10896 (_x39 : ¬ p true 3 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x19 : p false 4 5) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 3 4 := fun t => c736 h h2 h1 _x17 t _x13 h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 0 2 := fun t => c638 h h2 t _x13 _x19 _x17 h6
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c10744 h h8 _x28 _x25 _x39 h5 _x36 t _x30 _x22 _x33 _x27 _x29
  exact c10720 h _x28 h8 _x25 h5 _x39 _x24 h9 _x30 _x22 _x33 _x27 _x29
theorem c10897 (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10893 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h5 : ¬ p false 3 4 := fun t => c736 h h2 h1 h4 t _x13 h3
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 0 3 := fun t => c694 h h2 t h4 h9 _x13 h3
  have h11 : ¬ p false 1 4 := fun t => c10894 h t h9 _x24 _x7 h4 _x1 _x12 h3 _x28 _x13 h8 _x27 h0
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p false 0 4 := fun t => c10895 h t h11 h10 _x7 h5 h4 _x1 _x12 h3 _x13 h1
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c10896 h t h14 h12 h9 _x24 h4 h6 h7 _x36 _x28 _x13 _x27 _x29)
  have h16 : ¬ p true 4 6 := fun t => c145 h h14 h6 _x28 h7 h15 t
  have h17 : ¬ p true 2 5 := fun t => c10441 h _x40 h3 h5 _x1 h4 h11 h15 _x7 _x12 t _x13 _x27 h0
  have h18 : ¬ p true 1 6 := fun t => c183 h h14 h6 t h15 h7 h8
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c1895 h h0 h17 t _x40 _x27 h18 _x36 h16)
  exact c7587 h h7 _x36 _x27 h17 h0 h14 h6 h18 h15 h8 _x28 h19
theorem c10898 (_x4 : p false 0 4) (_x9 : ¬ p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c696 h _x4 t _x17 _x21 _x15 _x13
  exact c10895 h _x4 _x9 h0 _x7 _x16 _x17 _x1 _x12 _x15 _x13 _x5
theorem c10899 (_x39 : ¬ p true 3 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x31 : ¬ p true 1 5) (_x24 : p true 0 3) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x36 : ¬ p true 2 6) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c1908 h _x26 _x31 _x35 _x38 _x27 _x36 _x39 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c1911 h _x26 _x31 _x35 _x38 _x27 t _x36 _x39)
  exact c187 h _x24 _x22 h1 h0 _x34 _x33
theorem c10900 (_x24 : p true 0 3) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10893 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h5 : ¬ p false 3 4 := fun t => c736 h h2 h1 h4 t _x13 h3
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c10897 h t _x24 _x7 _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h11 : ¬ p true 1 5 := fun t => c67 h _x24 h7 t h10 h9 h8
  have h12 : ¬ p true 3 5 := fun t => c29 h _x24 h7 _x28 h9 h10 t
  have h13 : ¬ p true 2 5 := fun t => c33 h _x24 h7 _x28 t h10 h6
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h15 : ¬ p false 1 4 := fun t => c492 h h2 h1 h14 t _x13 h3
  have h16 : ¬ p false 0 4 := fun t => c10898 h t h15 _x21 _x7 h5 h4 _x1 _x12 h3 _x13 h1
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c10899 h t h13 h12 h11 _x24 h7 h8 _x36 h9 _x27 h0)
  have h19 : ¬ p true 4 6 := fun t => c145 h h17 h7 _x28 h8 h18 t
  have h20 : ¬ p true 1 6 := fun t => c183 h h17 h7 t h18 h8 h9
  exact c1910 h h0 h11 h13 h12 _x27 h20 _x36 h19
theorem c10901 (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10893 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h5 : ¬ p false 3 4 := fun t => c736 h h2 h1 h4 t _x13 h3
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 0 3 := fun t => c10900 h t _x21 _x7 _x1 _x12 _x36 _x28 _x13 _x27 _x29
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c694 h h2 h10 h4 t _x13 h3
  have h12 : ¬ p false 0 4 := fun t => c696 h t h10 h4 _x21 h3 _x13
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h15 : ¬ p true 2 5 := fun t => c37 h h14 h7 _x29 h8 t h13
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c690 h h2 h10 h4 h16 _x13 t
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c145 h h14 h7 _x28 h8 t h18
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 1 4 := fun t => c10700 h h20 h18 t _x1 h8 h4 h16 _x13 h2 _x29
  have h22 : ¬ p false 0 2 := fun t => c10747 h _x7 h10 h2 h11 t h17 h12 h20 h5 h3 _x1 h4 h16
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c2 h h22 t)
  exact c10744 h h24 _x28 h14 h19 h6 _x36 h18 h23 h7 h8 _x27 _x29
theorem c10902 (_x24 : p true 0 3) (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c10901 h t _x7 _x1 _x12 _x36 _x28 _x13 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c10893 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h7 : ¬ p false 3 4 := fun t => c736 h h4 h3 h6 t _x13 h5
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c10897 h t _x24 _x7 _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h13 : ¬ p true 3 6 := fun t => c761 h _x29 _x28 h11 h12 h1 t
  have h14 : ¬ p true 1 5 := fun t => c67 h _x24 h9 t h12 h11 h10
  have h15 : ¬ p true 3 5 := fun t => c29 h _x24 h9 _x28 h11 h12 t
  have h16 : ¬ p true 2 5 := fun t => c33 h _x24 h9 _x28 t h12 h8
  exact c10899 h h13 h16 h15 h14 _x24 h9 h10 _x36 h11 _x27 h2
theorem c10903 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10893 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 5 6 := fun t => c10901 h t _x7 _x1 _x12 _x36 _x28 _x13 _x27 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c10902 h t _x7 _x1 _x12 _x36 _x28 _x13 _x27 _x29
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c694 h h5 h11 h0 t _x13 h3
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c761 h _x29 _x28 h4 h13 h9 t
  have h15 : ¬ p true 1 6 := fun t => c791 h t _x29 h2 h4 h13 h9
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : ¬ p false 0 4 := fun t => c712 h h7 t _x13 h3 h16 h0
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c25 h h18 h1 _x28 h2 t h13
  have h20 : ¬ p true 2 5 := fun t => c37 h h18 h1 _x29 h2 t h13
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c1911 h h6 t h20 h19 _x27 h15 _x36 h14)
  have h23 : ¬ p false 4 6 := fun t => c690 h h5 h11 h0 h21 _x13 t
  have h24 : ¬ p true 4 6 := fun t => c793 h h22 _x29 h2 h4 t h9
  exact c20 h h23 h24
theorem c10904 (_x19 : p false 4 5) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10903 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10893 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h5 t _x13 h4
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p false 1 4 := fun t => c498 h h3 h2 _x19 t h0 h4
  have h12 : ¬ p false 1 6 := fun t => c500 h h3 h2 _x19 _x13 h0 t
  have h13 : ¬ p false 0 3 := fun t => c694 h h3 t h5 _x19 _x13 h4
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : ¬ p true 4 6 := fun t => c187 h _x24 h8 h15 t h10 h9
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 1 5 := fun t => c490 h h3 h2 t h0 _x13 h17
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c1220 h _x1 h11 h18 h12 h13 _x12 h6 t)
  have h21 : ¬ p true 2 5 := fun t => c61 h _x24 h8 h19 t h10 h7
  have h22 : ¬ p false 0 4 := fun t => c712 h h2 t _x13 h4 h20 h5
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h25 : ¬ p true 3 6 := fun t => c10692 h h20 t _x28 h17 h15 h5 h23 _x13 h3 h2
  exact c10896 h h25 h24 h14 _x19 _x24 h5 h8 h9 _x36 _x28 _x13 _x27 _x29
theorem c10905 (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10903 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10893 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h5 t _x13 h4
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p false 4 5 := fun t => c10904 h t _x24 _x1 _x12 _x36 _x28 _x13 _x27 _x29
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c67 h _x24 h8 t h12 h10 h9
  have h14 : ¬ p true 3 5 := fun t => c29 h _x24 h8 _x28 h10 h12 t
  have h15 : ¬ p true 2 5 := fun t => c33 h _x24 h8 _x28 t h12 h7
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c10899 h t h15 h14 h13 _x24 h8 h9 _x36 h10 _x27 h1)
  have h18 : ¬ p false 4 6 := fun t => c490 h h3 h2 h16 h0 _x13 t
  have h19 : ¬ p true 4 6 := fun t => c149 h _x24 h8 _x28 h10 t h17
  exact c20 h h18 h19
theorem c10906 (_x18 : p false 3 6) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x7 : p false 1 2) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 4 := fun t => c712 h _x5 t _x13 _x15 _x18 _x17
  have h1 : ¬ p false 1 6 := fun t => c318 h _x5 _x2 _x7 t _x18 _x17
  have h2 : ¬ p false 4 6 := fun t => c642 h _x5 _x2 _x13 t _x18 _x17
  exact c10850 h _x15 _x3 h0 h1 _x7 _x1 h2 _x17 _x13 _x6 _x5
theorem c10907 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c10893 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h8 : ¬ p false 3 4 := fun t => c736 h h3 h5 h7 t _x13 h1
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c10903 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29)
  have h11 : ¬ p true 0 3 := fun t => c10905 h t _x1 _x12 _x36 _x28 _x13 _x27 _x29
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c694 h h3 h12 h7 t _x13 h1
  have h14 : ¬ p false 1 5 := fun t => c362 h h3 h12 h7 t h10 h1
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : ¬ p true 0 2 := fun t => c69 h t h6 h16 h15 h9 h0
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h19 : ¬ p false 3 6 := fun t => c10906 h t h18 h12 h10 h7 _x1 h1 _x13 h3 h5
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c859 h t h16 h15 h2 h0 h20
  have h22 : ¬ p true 5 6 := fun t => c757 h h16 _x28 h2 h9 h20 t
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  exact c320 h h12 h18 h10 h23 h24 h7
theorem c10908 (_x17 : ¬ p false 3 5) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c10907 h t _x12 _x36 _x28 _x13 _x27 _x29)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 6 := fun t => c418 h h1 h3 t h2 _x13 h4
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 1 5 := fun t => c410 h h7 h3 t h4 _x13 h2
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h14 : ¬ p true 4 6 := fun t => c855 h h6 h9 h12 h10 h11 t
  have h15 : ¬ p false 2 5 := fun t => c398 h h7 h3 h13 h4 t h2
  have h16 : ¬ p false 5 6 := fun t => c396 h h1 h3 h13 _x13 h2 t
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h19 : ¬ p true 0 1 := fun t => c10888 h h17 _x24 h18 h9 h12 t h10 _x36 _x28 h11 _x27
  have h20 : ¬ p true 0 2 := fun t => c337 h _x24 t h17 h18 h6 _x29
  have h21 : ¬ p true 1 4 := fun t => c827 h h6 t h11 h10 h12 h18
  have h22 : ¬ p true 3 4 := fun t => c755 h h6 _x28 h11 t h12 h18
  exact c3404 h _x27 h20 h19 h10 h21 _x40 h14 h22 h18 h6 _x28
theorem c10910 (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10908 h t _x40 _x24 _x12 _x36 _x28 _x13 _x27 _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10907 h t _x12 _x36 _x28 _x13 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 5 := fun t => c410 h h3 h2 t h4 _x13 h1
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 0 4 := fun t => c712 h h10 t _x13 h1 h11 h0
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c10778 h h4 h13 _x28 h1 t h2 h7 h0 _x13 h3 h10
  have h15 : ¬ p true 3 5 := fun t => c127 h h13 _x24 t h6 _x28 h8
  have h16 : ¬ p true 2 5 := fun t => c113 h h13 _x24 _x29 h6 t h8
  exact c1893 h h9 h16 h15 _x40 _x27 _x36 _x39 h14
theorem c10911 (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10907 h t _x12 _x36 _x28 _x13 _x27 _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h7 : ¬ p false 1 5 := fun t => c410 h h3 h0 t h6 _x13 h1
  have h8 : ¬ p false 1 6 := fun t => c418 h h5 h0 t h1 _x13 h6
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c10908 h t _x40 _x24 _x12 _x36 _x28 _x13 _x27 _x29)
  have h12 : ¬ p false 3 4 := fun t => c736 h h3 h5 h11 t _x13 h1
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c10910 h t _x40 _x24 _x12 _x36 _x28 _x13 _x27 _x29)
  have h15 : ¬ p true 5 6 := fun t => c757 h h9 _x28 h2 h13 h14 t
  have h16 : ¬ p true 0 4 := fun t => c247 h t _x24 h14 h10 _x28 h2
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : ¬ p false 1 4 := fun t => c396 h h5 h0 t _x13 h1 h17
  have h20 : ¬ p false 3 6 := fun t => c712 h h5 h18 _x13 h1 t h11
  exact c10450 h h1 h8 h20 h6 h12 h0 h11 h19 _x7 _x12 _x13 h3
theorem c10912 (_x17 : ¬ p false 3 5) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10907 h t _x12 _x36 _x28 _x13 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h9 : ¬ p true 0 1 := fun t => c29 h _x24 t _x28 h3 _x40 h7
  have h10 : ¬ p false 1 5 := fun t => c492 h h4 h6 t h8 _x13 h2
  have h11 : ¬ p false 5 6 := fun t => c396 h h6 h0 h8 _x13 h2 t
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : ¬ p true 0 2 := fun t => c97 h _x24 t h3 _x40 h12 _x29
  have h15 : ¬ p true 0 4 := fun t => c117 h t _x24 h1 _x28 h12 _x40
  have h16 : ¬ p true 3 6 := fun t => c761 h _x29 _x28 h3 _x40 h13 t
  have h17 : ¬ p true 1 6 := fun t => c791 h t _x29 h1 h3 _x40 h13
  have h18 : ¬ p true 4 6 := fun t => c793 h h12 _x29 h1 h3 t h13
  exact c1151 h h9 h14 h15 h5 h17 _x36 h16 h18
theorem c10913 (_x18 : p false 3 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 0 4 := fun t => c712 h h2 t _x13 _x15 _x18 _x17
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c117 h h4 _x24 h0 _x28 t _x40
  have h6 : ¬ p true 2 5 := fun t => c109 h h4 _x24 _x29 _x28 t _x40
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : ¬ p false 4 6 := fun t => c406 h _x6 _x1 h7 h8 _x13 t
  have h10 : ¬ p false 1 4 := fun t => c492 h _x6 h2 h7 t _x13 _x15
  have h11 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 h7 t _x13 _x15
  have h12 : ¬ p false 0 3 := fun t => c288 h t _x1 h7 h8 _x15 _x18
  have h13 : ¬ p false 1 3 := fun t => c278 h _x6 _x1 t _x17 h8 _x15
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c6931 h h13 h10 h3 h9 _x12 h12 _x29 h11 h6 t)
  exact c237 h h4 _x24 h0 _x28 h15 h14
theorem c10914 (_x10 : p false 1 5) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 6 := fun t => c10913 h t _x17 _x40 _x24 _x1 _x12 _x15 _x28 _x13 h3 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h2 _x40 t h5
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c396 h h1 _x1 t _x13 _x15 h7
  have h9 : ¬ p false 4 5 := fun t => c410 h h3 _x1 _x10 t _x13 _x15
  have h10 : ¬ p false 0 4 := fun t => c414 h t _x1 _x10 h7 _x15 _x13
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c247 h h11 _x24 h5 t _x28 h2
  have h13 : ¬ p true 2 5 := fun t => c109 h h11 _x24 _x29 _x28 t _x40
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : ¬ p false 4 6 := fun t => c422 h h1 _x1 h14 t _x13 h15
  have h17 : ¬ p false 0 3 := fun t => c300 h t _x1 h14 _x15 h15 _x17
  have h18 : ¬ p false 1 3 := fun t => c278 h h3 _x1 t _x17 h15 _x15
  exact c1629 h h17 h18 _x12 h4 h10 h8 h9 h16
theorem c10915 (_x24 : p true 0 3) (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10907 h t _x12 _x36 _x28 _x13 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c10911 h t _x24 _x7 _x12 _x36 _x28 _x13 _x27 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c10912 h t h6 _x24 _x12 _x36 _x28 _x13 _x27 _x29)
  have h8 : ¬ p false 3 6 := fun t => c10913 h t h7 h6 _x24 h0 _x12 h2 _x28 _x13 h4 _x29
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h3 h6 t h9
  have h11 : ¬ p false 1 5 := fun t => c10914 h t h7 h6 _x24 h0 _x12 h2 _x28 _x13 _x27 _x29
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c97 h _x24 t h3 h6 h12 _x29
  have h14 : ¬ p true 0 1 := fun t => c67 h _x24 t h12 h6 h3 h1
  have h15 : ¬ p true 0 4 := fun t => c117 h t _x24 h1 _x28 h12 h6
  have h16 : ¬ p true 1 6 := fun t => c859 h t h12 h6 h3 h1 h9
  have h17 : ¬ p true 4 6 := fun t => c751 h h12 _x28 h1 h9 t h6
  exact c1149 h h14 h13 h15 h5 h16 _x36 h17 h10
theorem c10916 (_x40 : ¬ p true 4 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 1 5 := fun t => c410 h h1 _x1 t h4 _x13 _x15
  have h6 : ¬ p false 1 6 := fun t => c418 h h3 _x1 t _x15 _x13 h4
  have h7 : ¬ p false 3 5 := fun t => c694 h h1 _x3 t h4 _x13 _x15
  have h8 : ¬ p false 3 6 := fun t => c698 h h3 _x3 t _x15 _x13 h4
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t h7)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h14 : ¬ p true 4 6 := fun t => c855 h h10 h9 h11 _x33 h0 t
  have h15 : ¬ p false 5 6 := fun t => c396 h h3 _x1 h12 _x13 _x15 t
  have h16 : ¬ p false 2 5 := fun t => c398 h h1 _x1 h12 h4 t _x15
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h19 : ¬ p true 3 4 := fun t => c755 h h10 _x28 h0 t h11 h17
  have h20 : ¬ p true 1 4 := fun t => c827 h h10 t h0 _x33 h11 h17
  exact c3743 h h11 h19 _x28 h14 h20 _x33 h13 _x29 h18 _x40 h17 h10
theorem c10917 (_x9 : p false 1 4) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 5 6 := fun t => c396 h h1 _x1 _x9 _x13 _x15 t
  have h3 : ¬ p false 3 6 := fun t => c168 h _x3 _x1 _x9 _x13 _x15 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  exact c761 h _x29 _x28 _x34 _x40 h4 h5
theorem c10918 (_x10 : p false 1 5) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h1 : ¬ p false 2 5 := fun t => c288 h _x3 _x1 _x10 t _x15 _x18
  have h2 : ¬ p false 0 2 := fun t => c292 h t _x1 _x10 _x17 _x18 _x15
  exact c10334 h _x15 h0 _x3 h2 _x17 _x9 _x18 _x7 _x12 h1 _x13 _x6 _x5
theorem c10919 (_x39 : ¬ p true 3 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x40 : p true 4 5) (_x3 : p false 0 3) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 4 5 := fun t => c694 h h0 _x3 _x17 t _x13 h1
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c736 h h0 h4 _x17 t _x13 h1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p false 0 4 := fun t => c712 h h4 t _x13 h1 h9 _x17
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p false 1 5 := fun t => c10918 h t h9 _x17 _x9 _x3 _x7 _x1 _x12 h1 _x13 h0 h4
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c85 h h11 t h7 _x29 h13 _x40
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c642 h h4 h15 _x13 t h9 _x17
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p true 5 6 := fun t => c793 h h13 _x29 h7 h8 h17 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c280 h h15 _x1 t _x17 h19 h1
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1263 h _x7 h20 h12 t h10 h5 h2 h16)
  have h22 : ¬ p false 2 5 := fun t => c304 h h15 _x1 h21 h9 _x17 t
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h24 : ¬ p true 1 6 := fun t => c795 h t _x29 h7 h23 _x40 h17
  have h25 : ¬ p true 0 1 := fun t => c37 h h11 t _x29 h7 h23 _x40
  exact c3610 h h3 h14 h25 h6 _x39 h24 h13 h7 h18 _x36 h23
theorem c10920 (_x20 : p false 4 6) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c694 h _x6 _x3 _x17 t _x13 _x15
  have h1 : ¬ p false 2 5 := fun t => c406 h _x6 _x1 _x10 t _x13 _x20
  exact c10452 h _x3 h0 _x15 _x20 _x21 _x16 _x17 _x9 _x7 _x12 h1 _x13
theorem c10921 (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x3 : p false 0 3) (_x7 : ¬ p false 1 2) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c10916 h t _x3 _x1 h1 _x15 _x28 _x13 _x27 _x29)
  have h4 : ¬ p false 1 4 := fun t => c10917 h t h3 _x3 _x1 _x15 _x28 _x13 h2 _x29
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 h4 t)
  have h7 : ¬ p false 0 4 := fun t => c10753 h _x3 t _x28 _x39 _x15 h5 h1 h6 _x13 h0
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h2 h3 t _x39
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c736 h h0 h12 h6 t _x13 _x15
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h15 : ¬ p false 4 6 := fun t => c10920 h t h14 h10 h13 h6 h4 _x3 _x7 _x1 _x12 _x15 _x13 h0
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h17 : ¬ p true 0 2 := fun t => c193 h h8 t _x28 _x29 _x39 h16
  have h18 : ¬ p true 2 5 := fun t => c773 h _x29 _x28 t h3 h16 _x39
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : ¬ p true 1 6 := fun t => c3815 h _x31 _x39 h2 h1 h5 _x29 t h16 h9 h18 _x28
  have h21 : ¬ p false 1 6 := fun t => c340 h _x3 h19 _x15 t h14 h6
  exact c11 h h21 h20
theorem c10922 (_x7 : ¬ p false 1 2) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10907 h t _x12 _x36 _x28 _x13 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 0 3 := fun t => c10915 h t _x7 _x12 _x36 _x28 _x13 _x27 _x29
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c10916 h t h8 h0 h1 h2 _x28 _x13 _x27 _x29)
  have h10 : ¬ p false 1 4 := fun t => c10917 h t h9 h8 h0 h2 _x28 _x13 h3 _x29
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 h10 t)
  have h12 : ¬ p false 3 4 := fun t => c736 h h4 h6 h11 t _x13 h2
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c10919 h t h11 h10 h9 h8 _x7 h0 _x12 _x36 _x13 _x27 _x29)
  have h15 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h3 h9 t h14
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10921 h t h14 h8 _x7 h0 _x12 h2 _x28 _x13 _x27 _x29)
  have h17 : ¬ p true 1 6 := fun t => c859 h t h16 h9 h3 h1 h14
  have h18 : ¬ p true 4 6 := fun t => c751 h h16 _x28 h1 h14 t h9
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p true 2 5 := fun t => c3645 h h16 h9 _x28 t h13 h1 h3 h18 h17 _x29 h15 _x36
  have h21 : ¬ p false 2 5 := fun t => c300 h h8 h0 h19 h2 t h11
  exact c14 h h21 h20
theorem c10923 (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10922 h t _x12 _x36 _x28 _x13 _x27 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c10907 h t _x12 _x36 _x28 _x13 _x27 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c10910 h t _x40 _x24 _x12 _x36 _x28 _x13 _x27 _x29)
  have h10 : ¬ p false 1 4 := fun t => c498 h h5 h7 h8 t h0 h3
  have h11 : ¬ p false 5 6 := fun t => c382 h h5 h1 h0 _x13 h8 t
  have h12 : ¬ p false 1 5 := fun t => c410 h h5 h1 t h8 _x13 h3
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  exact c829 h h15 h13 h4 h2 h9 h14
theorem c10924 (_x24 : p true 0 3) (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10907 h t _x12 _x36 _x28 _x13 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c10923 h t _x24 _x12 _x36 _x28 _x13 _x27 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c10912 h t h6 _x24 _x12 _x36 _x28 _x13 _x27 _x29)
  have h8 : ¬ p false 3 6 := fun t => c10913 h t h7 h6 _x24 h0 _x12 h2 _x28 _x13 h4 _x29
  have h9 : ¬ p false 1 5 := fun t => c10914 h t h7 h6 _x24 h0 _x12 h2 _x28 _x13 _x27 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h3 h6 t h10
  have h13 : ¬ p true 0 2 := fun t => c97 h _x24 t h3 h6 h11 _x29
  have h14 : ¬ p true 0 1 := fun t => c67 h _x24 t h11 h6 h3 h1
  have h15 : ¬ p true 0 4 := fun t => c117 h t _x24 h1 _x28 h11 h6
  have h16 : ¬ p true 1 6 := fun t => c859 h t h11 h6 h3 h1 h10
  have h17 : ¬ p true 4 6 := fun t => c751 h h11 _x28 h1 h10 t h6
  exact c1149 h h14 h13 h15 h5 h16 _x36 h17 h12
theorem c10925 (_x12 : ¬ p false 2 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10907 h t _x12 _x36 _x28 _x13 _x27 _x29)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c10922 h t _x12 _x36 _x28 _x13 _x27 _x29)
  have h7 : ¬ p true 0 3 := fun t => c10924 h t _x12 _x36 _x28 _x13 _x27 _x29
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c10916 h t h8 h5 h4 h0 _x28 _x13 _x27 _x29)
  have h10 : ¬ p false 1 4 := fun t => c10917 h t h9 h8 h5 h0 _x28 _x13 h1 _x29
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 h10 t)
  have h12 : ¬ p false 3 6 := fun t => c270 h h3 h5 h6 h0 t h11
  have h13 : ¬ p false 5 6 := fun t => c272 h h8 h5 h6 h0 t h11
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  exact c761 h _x29 _x28 h1 h9 h15 h14
theorem c10926 (_x19 : p false 4 5) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c10925 h t _x36 _x28 _x13 _x27 _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c738 h h4 h6 _x19 _x13 h1 t
  have h8 : ¬ p false 3 4 := fun t => c740 h h4 h6 _x19 t h1 h2
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h10 : ¬ p true 4 6 := fun t => c149 h _x24 h0 _x28 h3 t h9
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 3 5 := fun t => c734 h h4 h6 t h1 _x13 h11
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t h12)
  have h15 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h13 t
  have h16 : ¬ p false 1 2 := fun t => c498 h h4 h6 _x19 h14 t h2
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  exact c10526 h _x19 h17 h11 h8 h2 _x1 h14 h16 h1 _x13 h4 h6
theorem c10928 (_x31 : ¬ p true 1 5) (_x7 : ¬ p false 1 2) (_x4 : ¬ p false 0 4) (_x39 : ¬ p true 3 6) (_x35 : ¬ p true 2 5) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x38 : ¬ p true 3 5) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c1911 h h5 _x31 _x35 _x38 _x27 t _x36 _x39)
  have h9 : ¬ p false 1 3 := fun t => c372 h h4 h6 h7 t _x12 h2
  have h10 : ¬ p true 0 2 := fun t => c217 h _x24 t h3 h1 h8 _x29
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c1278 h _x1 _x7 h9 t _x4 _x16 _x19 _x20)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  exact c328 h h6 h12 _x12 h0 h11 h7
theorem c10929 (_x7 : ¬ p false 1 2) (_x4 : ¬ p false 0 4) (_x39 : ¬ p true 3 6) (_x35 : ¬ p true 2 5) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x38 : ¬ p true 3 5) (_x19 : ¬ p false 4 5) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10928 h t _x7 _x4 _x39 _x35 _x20 _x16 _x38 _x19 _x24 _x1 _x12 _x36 _x27 _x29)
  have h11 : ¬ p true 0 2 := fun t => c97 h _x24 t h6 h4 h10 _x29
  have h12 : ¬ p true 5 6 := fun t => c537 h _x24 h5 h10 t h2 h3
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c10548 h t _x19 h13 _x16 _x1 _x4 h14 _x20 _x7 _x12 h7)
  have h16 : ¬ p false 1 3 := fun t => c376 h h7 h9 h1 _x12 t h15
  have h17 : ¬ p false 1 5 := fun t => c328 h h9 h13 _x12 h0 h15 t
  exact c1283 h _x1 _x7 h16 h17 _x4 _x16 _x19 _x20
theorem c10930 (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c10925 h t _x36 _x28 _x13 _x27 _x29)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c10926 h t _x24 _x1 _x36 _x28 _x13 _x27 _x29
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c29 h _x24 h0 _x28 h3 h8 t
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c736 h h4 h6 h10 t _x13 h2
  have h12 : ¬ p false 4 6 := fun t => c734 h h4 h6 h10 h1 _x13 t
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p true 2 5 := fun t => c33 h _x24 h0 _x28 t h8 h13
  have h16 : ¬ p true 3 6 := fun t => c149 h _x24 h0 _x28 h3 h14 t
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c712 h h6 t _x13 h2 h17 h10
  have h19 : p false 1 2 := Classical.byContradiction (fun t => c10929 h t h18 h16 h15 h12 h11 h9 h7 _x24 _x1 h1 _x36 _x27 _x29)
  have h20 : ¬ p false 1 6 := fun t => c380 h h4 h6 h10 h1 h19 t
  have h21 : ¬ p false 1 3 := fun t => c378 h h4 h6 h10 t h19 h2
  exact c10855 h h17 h18 h21 h11 h20 h19 _x1 h12 h1 _x13 h4 h6
theorem c10931 (_x19 : p false 4 5) (_x3 : p false 0 3) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10925 h t _x36 _x28 _x13 _x27 _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c678 h h5 _x3 h0 h1 t _x19
  have h7 : ¬ p false 3 5 := fun t => c694 h h3 _x3 t _x19 _x13 h1
  have h8 : ¬ p false 5 6 := fun t => c670 h h3 _x3 h0 _x13 _x19 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  exact c765 h _x29 _x28 h2 h9 h11 h10
theorem c10932 (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x17 : ¬ p false 3 5) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c672 h _x5 _x3 _x12 _x13 _x20 t
  have h1 : ¬ p false 2 5 := fun t => c702 h _x5 _x3 _x18 _x20 _x13 t
  exact c1327 h _x1 _x7 _x8 _x11 h1 _x17 _x19 h0
theorem c10933 (_x20 : ¬ p false 4 6) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 3 := fun t => c10930 h t _x1 _x36 _x28 _x13 _x27 _x29
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p false 4 5 := fun t => c10931 h t h2 _x36 _x28 _x13 _x27 _x29
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c10925 h t _x36 _x28 _x13 _x27 _x29)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h9 : ¬ p false 1 6 := fun t => c238 h h6 h2 h7 _x13 h8 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c759 h h10 _x28 h0 h4 h5 t
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h16 : ¬ p false 1 5 := fun t => c492 h h6 h14 t h8 _x13 h15
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h18 : ¬ p true 5 6 := fun t => c765 h _x29 _x28 h0 h17 t h5
  have h19 : ¬ p true 2 5 := fun t => c811 h h10 _x29 h5 t h0 h17
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h22 : ¬ p false 0 4 := fun t => c708 h h14 t _x13 h7 h12 h20
  have h23 : ¬ p false 3 4 := fun t => c684 h h14 h2 t _x13 h15 h20
  exact c7816 h h16 _x1 h9 h21 _x20 h22 h23 h3 h20 h2 h6
theorem c10934 (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c10930 h t _x1 _x36 _x28 _x13 _x27 _x29
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : ¬ p false 4 5 := fun t => c10931 h t h1 _x36 _x28 _x13 _x27 _x29
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c10925 h t _x36 _x28 _x13 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h12 : ¬ p true 0 2 := fun t => c5792 h h4 _x29 h10 t
  have h13 : ¬ p false 1 6 := fun t => c238 h h7 h1 h4 _x13 h11 t
  have h14 : ¬ p false 1 3 := fun t => c230 h h7 h1 t h11 _x13 h5
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : ¬ p true 3 6 := fun t => c759 h h16 _x28 h6 h3 h10 t
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c10933 h t _x17 _x1 _x36 _x28 _x13 _x27 _x29)
  have h20 : ¬ p false 1 2 := fun t => c196 h h1 h15 t h11 h19 h18
  exact c10932 h h19 h20 h18 h14 h13 _x17 h2 h1 _x1 h4 _x13 h9
theorem c10936 (_x10 : p false 1 5) (_x4 : ¬ p false 0 4) (_x7 : ¬ p false 1 2) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c372 h _x6 _x5 _x10 t _x12 _x15
  have h1 : ¬ p false 1 6 := fun t => c360 h _x5 _x3 _x12 _x15 t _x10
  exact c1278 h _x1 _x7 h0 h1 _x4 _x16 _x19 _x20
theorem c10937 (_x4 : ¬ p false 0 4) (_x7 : ¬ p false 1 2) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x17 : p false 3 5) (_x19 : ¬ p false 4 5) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p false 1 5 := fun t => c10936 h t _x4 _x7 _x20 _x16 _x19 _x3 _x1 _x12 _x15 _x6 h2
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c1283 h _x1 _x7 t h4 _x4 _x16 _x19 _x20)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1273 h _x1 _x7 h4 t _x4 _x16 _x19 _x20)
  have h8 : ¬ p false 2 5 := fun t => c376 h _x6 h2 t _x12 h6 h7
  have h9 : ¬ p false 0 2 := fun t => c338 h h2 t _x15 h7 h6 _x17
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  exact c99 h h3 h11 h10 h5 _x29 h0
theorem c10938 (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10934 h t _x1 _x36 _x28 _x13 _x27 _x29)
  have h1 : ¬ p true 0 3 := fun t => c10930 h t _x1 _x36 _x28 _x13 _x27 _x29
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p false 4 5 := fun t => c10931 h t h2 _x36 _x28 _x13 _x27 _x29
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c10925 h t _x36 _x28 _x13 _x27 _x29)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c706 h h8 _x4 _x13 h5 h0 t
  have h12 : ¬ p false 3 6 := fun t => c712 h h10 _x4 _x13 h6 t h0
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  exact c761 h _x29 _x28 h7 h4 h13 h14
theorem c10939 (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10925 h t _x36 _x28 _x13 _x27 _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 0 3 := fun t => c10930 h t _x1 _x36 _x28 _x13 _x27 _x29
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c10931 h t h6 _x36 _x28 _x13 _x27 _x29
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c10934 h t _x1 _x36 _x28 _x13 _x27 _x29)
  have h9 : ¬ p false 3 4 := fun t => c736 h h2 h4 h8 t _x13 h1
  have h10 : ¬ p false 4 6 := fun t => c734 h h2 h4 h8 h0 _x13 t
  have h11 : ¬ p false 0 4 := fun t => c10938 h t _x1 _x36 _x28 _x13 _x27 _x29
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c10937 h h11 t h10 h9 h8 h7 h6 _x1 h0 h1 h2 _x29)
  have h13 : ¬ p false 1 6 := fun t => c380 h h2 h4 h8 h0 h12 t
  exact c10850 h h1 h6 h11 h13 h12 _x1 h10 h8 _x13 h2 h4
theorem c10940 (_x9 : p false 1 4) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c166 h _x6 _x1 _x9 _x13 _x12 t
  have h1 : ¬ p false 3 4 := fun t => c170 h _x6 _x1 _x9 t _x12 _x15
  have h2 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h3 : ¬ p false 5 6 := fun t => c396 h _x5 _x1 _x9 _x13 _x15 t
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  exact c757 h h6 _x28 _x34 h5 h4 h7
theorem c10941 (_x8 : p false 1 3) (_x37 : p true 3 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c298 h h1 _x1 t _x15 _x12 _x17
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 5 6 := fun t => c276 h h1 _x1 _x8 _x12 _x15 t
  have h7 : ¬ p false 2 5 := fun t => c278 h h5 _x1 _x8 _x17 t _x15
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  exact c803 h h3 _x29 _x37 h4 h9 h8
theorem c10942 (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x11 : ¬ p false 1 6) (_x10 : ¬ p false 1 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 4 6 := fun t => c734 h _x6 _x5 _x17 _x12 _x13 t
  have h1 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h2 : ¬ p false 0 4 := fun t => c712 h _x5 t _x13 _x15 _x18 _x17
  have h3 : ¬ p false 4 5 := fun t => c738 h _x6 _x5 t _x13 _x12 _x18
  exact c1263 h _x7 _x8 _x10 _x11 h2 h1 h3 h0
theorem c10943 (_x7 : ¬ p false 1 2) (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c10925 h t _x36 _x28 _x13 _x27 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10939 h t _x36 _x28 _x13 _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p false 1 4 := fun t => c10940 h t h2 h1 h0 _x28 _x13 h6 h5 h4
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 h7 t)
  have h9 : ¬ p false 3 4 := fun t => c736 h h5 h4 h8 t _x13 h0
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 1 3 := fun t => c10941 h t h10 h8 h2 h1 h0 _x27 _x29
  have h12 : ¬ p false 1 6 := fun t => c298 h h4 h2 t h0 h1 h8
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 4 6 := fun t => c734 h h5 h4 h8 h1 _x13 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : ¬ p false 1 5 := fun t => c290 h h5 h2 t h8 h1 h0
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p false 3 6 := fun t => c10942 h t _x7 h11 h12 h16 h8 h1 h0 _x13 h5 h4
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h18 t)
  have h20 : ¬ p true 5 6 := fun t => c757 h h17 _x28 h6 h10 h19 t
  have h21 : ¬ p true 2 5 := fun t => c823 h h17 _x29 h19 h15 h6 t
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h24 : ¬ p false 0 4 := fun t => c706 h h5 t _x13 h1 h8 h22
  have h25 : ¬ p false 0 3 := fun t => c10876 h h0 _x7 t h24 h2 h1 h8 h23 _x13 h5 h4
  have h26 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h27 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  exact c247 h h26 h27 h19 h13 _x28 h6
theorem c10944 (_x36 : ¬ p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c10925 h t _x36 _x28 _x13 _x27 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c10939 h t _x36 _x28 _x13 _x27 _x29)
  have h7 : ¬ p false 1 4 := fun t => c10940 h t h6 h5 h4 _x28 _x13 h0 h1 h3
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c7932 h _x28 _x29 h7 t)
  have h9 : ¬ p false 3 4 := fun t => c736 h h1 h3 h8 t _x13 h4
  have h10 : ¬ p false 1 5 := fun t => c290 h h1 h6 t h8 h5 h4
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c10943 h t _x36 _x28 _x13 _x27 _x29)
  have h14 : ¬ p false 3 6 := fun t => c270 h h3 h6 h13 h4 t h8
  have h15 : ¬ p false 5 6 := fun t => c262 h h1 h6 h13 h5 h8 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  exact c757 h h12 _x28 h0 h11 h16 h17
theorem c10945 (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x25 : ¬ p true 0 4) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 1 6 := fun t => c341 h _x24 _x23 _x36 t _x31 _x38
  have h2 : ¬ p true 1 4 := fun t => c93 h _x24 _x23 h0 t _x31 _x38
  have h3 : ¬ p true 3 4 := fun t => c65 h _x23 _x22 _x31 _x38 t h0
  exact c8361 h h3 _x27 h1 _x39 _x40 _x24 h2 _x23 _x25 _x31 _x29
theorem c10946 (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h9 : ¬ p false 1 5 := fun t => c492 h h7 h6 t h8 _x13 _x15
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c63 h t h4 h10 h1 h3 h2
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h13 : ¬ p true 5 6 := fun t => c295 h _x24 h4 h10 t h12 h3
  have h14 : ¬ p true 4 5 := fun t => c29 h _x24 h4 _x28 h2 t h1
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : ¬ p false 0 3 := fun t => c698 h h6 t h0 _x15 _x13 h16
  have h18 : ¬ p true 0 2 := fun t => c10945 h t h14 _x24 _x39 h11 h10 h1 h4 h12 _x27 _x29
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c10885 h h19 h17 t h15 _x7 h9 h8 _x17 _x1 _x12 _x13 h6
  exact c10348 h _x15 h20 h16 _x1 h19 h8 h0 _x7 _x12 _x13 h7 h6
end A5.SevenCert
