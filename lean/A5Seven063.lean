import A5Seven062
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c13813 (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x31 : ¬ p true 1 5) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c467 h _x27 _x25 _x30 _x28 t _x42
  have h1 : ¬ p true 0 2 := fun t => c431 h _x27 t _x28 _x30 _x40 _x42
  have h2 : ¬ p true 2 6 := fun t => c469 h _x26 _x25 _x30 _x28 t _x42
  exact c1199 h _x22 _x29 _x31 _x32 h1 _x33 h0 h2
theorem c13814 (_x42 : p true 5 6) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t _x28 _x34 _x41
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p true 2 3 := fun t => c671 h _x27 _x24 t _x34 _x40 _x42
  have h4 : ¬ p true 3 5 := fun t => c13812 h t h3 _x42 h0 _x41 _x24 _x22 _x25 _x34 _x32 _x27 _x29
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p true 1 4 := fun t => c13813 h t h3 _x42 h0 _x22 _x40 _x25 _x26 _x32 _x27 _x29 _x28
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c1242 h _x22 h6 h0 _x32 h3 _x37 h4 t)
  have h9 : ¬ p false 2 5 := fun t => c838 h h1 h7 h2 h5 t _x15
  have h10 : ¬ p true 2 5 := fun t => c13328 h _x24 _x26 _x34 _x37 t _x40 _x42 h8
  exact c14 h h9 h10
theorem c13815 (_x33 : ¬ p true 2 3) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x3 : ¬ p false 0 3) (_x22 : ¬ p true 0 1) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 1 5 := fun t => c491 h _x27 h1 t _x28 h0 _x41
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p false 1 4 := fun t => c836 h _x10 t _x16 h6 _x15 _x21
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c495 h _x27 h1 t _x28 h8 _x41
  have h10 : ¬ p true 2 6 := fun t => c499 h _x27 h1 h4 h8 _x28 t
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c1199 h _x22 _x29 h2 _x32 t _x33 h9 h10)
  have h13 : ¬ p false 4 6 := fun t => c808 h _x10 h5 _x16 t _x15 h11
  have h14 : ¬ p false 0 6 := fun t => c274 h t _x1 h5 h6 h11 _x21
  have h15 : ¬ p true 3 5 := fun t => c77 h h3 h12 _x28 h8 h4 t
  have h16 : ¬ p true 3 6 := fun t => c197 h h3 h12 _x28 h8 _x41 t
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c1014 h t _x3 _x5 h14 h7 _x13 _x19 h13)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  exact c292 h h17 _x1 _x10 h18 h19 _x15
theorem c13816 (_x41 : p true 4 6) (_x22 : ¬ p true 0 1) (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p false 2 4 := fun t => c13802 h t _x1 _x10 h1 _x32 _x15 _x27 _x37 _x29 _x28
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : ¬ p false 0 3 := fun t => c13811 h t _x22 h4 _x25 h3 _x1 _x10 h1 _x32 _x15 _x27 _x37 h0 _x28
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : ¬ p true 5 6 := fun t => c13814 h t _x41 h6 _x22 h4 _x25 h3 h1 _x32 _x15 _x27 _x37 _x29 _x28
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c13815 h t h9 _x41 h5 _x22 _x19 h2 _x1 _x10 _x5 _x32 _x15 _x27 h7 _x29 _x28)
  have h11 : ¬ p true 3 6 := fun t => c739 h _x27 h1 h4 h3 h10 t
  have h12 : ¬ p true 2 5 := fun t => c675 h _x27 h6 h10 t h4 _x41
  have h13 : ¬ p true 1 4 := fun t => c115 h h1 h6 h10 _x28 t h4
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  exact c840 h _x10 h16 h7 h14 _x15 h15
theorem c13817 (_x21 : ¬ p false 5 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 2 3 := fun t => c671 h _x27 h1 t _x34 h2 h3
  have h5 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 h0 h3
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h8 : ¬ p false 0 4 := fun t => c178 h t _x1 _x11 _x15 h6 _x16
  have h9 : ¬ p false 0 6 := fun t => c170 h t _x1 h7 _x16 h6 _x15
  have h10 : ¬ p false 3 5 := fun t => c846 h _x10 h7 _x20 _x15 h6 t
  exact c1062 h _x2 _x3 h8 h9 _x14 h10 _x19 _x21
theorem c13818 (_x42 : p true 5 6) (_x21 : p false 5 6) (_x35 : p true 2 5) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c671 h _x27 _x24 t _x34 _x40 _x42
  have h1 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 _x35 _x42
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c836 h _x10 h3 _x16 h2 _x15 _x21
theorem c13819 (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x40 : p true 4 5) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c13784 h _x33 t _x41 _x42 _x40 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28)
  have h3 : ¬ p false 1 4 := fun t => c836 h _x10 t h0 h1 _x15 _x21
  have h4 : ¬ p true 1 4 := fun t => c77 h _x24 _x23 _x28 t _x40 h2
  exact c9 h h3 h4
theorem c13820 (_x19 : ¬ p false 4 5) (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c13772 h t _x5 _x15 _x37 _x29 _x7)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c13792 h t _x5 _x15 _x37 _x29 _x7)
  have h6 : ¬ p false 2 4 := fun t => c13802 h t h5 h4 h3 h2 _x15 h1 _x37 _x29 h0
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h12 : ¬ p true 0 1 := fun t => c13805 h t _x19 _x5 _x15 _x37 _x29 _x7
  have h13 : ¬ p false 0 3 := fun t => c13811 h t h12 h11 _x25 h7 h5 h4 h3 h2 _x15 h1 _x37 h10 h0
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c13816 h t h12 _x19 _x25 h5 h4 _x5 h2 _x15 h1 _x37 _x29 h0
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p true 1 5 := fun t => c13747 h h11 h14 h15 h7 _x25 t h2 h1 _x37 _x29 h0
  have h18 : ¬ p false 2 5 := fun t => c808 h h4 h10 h9 h16 _x15 t
  have h19 : ¬ p false 0 2 := fun t => c160 h t h5 h10 h9 h16 _x15
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c13817 h t h19 h18 h16 h13 _x19 _x25 h7 h5 h4 h8 _x15 h1 h9 h0)
  have h23 : ¬ p true 5 6 := fun t => c13818 h t h22 h20 h14 h11 _x25 h7 h4 _x15 h1 h9 h0
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c13819 h t h23 h22 h21 h15 h14 h11 h4 h3 h2 _x15 h1 _x37 _x29 h0)
  have h25 : ¬ p false 2 3 := fun t => c12265 h t h24 h14 h8 h22 h9 h3 _x15 h4 h0
  have h26 : ¬ p true 3 6 := fun t => c739 h h1 h3 h11 h7 h24 t
  have h27 : ¬ p true 1 4 := fun t => c115 h h3 h14 h24 h0 t h11
  have h28 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h26)
  have h29 : p true 2 6 := Classical.byContradiction (fun t => c1392 h h12 _x29 h27 h17 t h26 h15 h23)
  have h30 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h27)
  have h31 : ¬ p false 0 4 := fun t => c534 h t h5 h4 h22 h28 h9
  have h32 : ¬ p true 3 5 := fun t => c725 h h1 _x25 h11 t h24 h29
  have h33 : p false 0 6 := Classical.byContradiction (fun t => c916 h h13 h31 _x5 t _x7 h25 h6 h18)
  have h34 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h32)
  exact c514 h h33 h5 h30 h9 h34 h22
theorem c13822 (_x3 : p false 0 3) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c548 h _x3 _x1 _x11 t _x19 _x16
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 4 6 := fun t => c389 h _x25 _x22 _x28 _x35 h1 t
  have h3 : ¬ p true 3 6 := fun t => c709 h _x26 _x25 _x34 _x33 t h1
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  exact c532 h _x3 _x1 _x10 _x19 h4 h5
theorem c13823 (_x42 : p true 5 6) (_x3 : ¬ p false 0 3) (_x22 : p true 0 1) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 4 6 := fun t => c389 h _x25 _x22 h4 h1 _x42 t
  have h6 : ¬ p true 3 5 := fun t => c707 h _x27 _x25 h2 h0 t _x42
  have h7 : ¬ p true 3 6 := fun t => c709 h h3 _x25 h2 h0 t _x42
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h11 : ¬ p false 0 6 := fun t => c506 h t _x1 _x8 h9 _x19 h8
  have h12 : ¬ p false 0 4 := fun t => c540 h t _x1 _x11 h10 h9 _x19
  exact c916 h _x3 h12 _x5 h11 _x7 _x12 _x13 _x14
theorem c13824 (_x22 : p true 0 1) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 0 3 := fun t => c13822 h t _x22 h0 h1 _x19 _x25 h2 _x1 _x10 h3 _x11 _x16 h4
  have h6 : ¬ p true 5 6 := fun t => c13823 h t h5 _x22 _x12 _x14 _x19 _x25 _x13 _x1 _x5 _x11 _x27 _x8 _x7
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c502 h t _x1 _x8 _x16 _x19 h7
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c916 h h5 t _x5 h8 _x7 _x12 _x13 _x14)
  have h10 : ¬ p false 3 6 := fun t => c534 h h9 _x1 _x10 h7 t _x16
  have h11 : ¬ p false 3 5 := fun t => c546 h h9 _x1 _x11 h7 t _x16
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  exact c711 h _x27 _x25 h2 h1 h13 h12
theorem c13825 (_x3 : p false 0 3) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p false 5 6 := fun t => c548 h _x3 _x1 h0 t _x19 h1
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h4 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t h3
  have h5 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 _x35 h3
  have h6 : ¬ p true 3 5 := fun t => c707 h _x27 _x25 _x34 _x33 t h3
  have h7 : ¬ p true 3 6 := fun t => c709 h _x26 _x25 _x34 _x33 t h3
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : ¬ p true 4 6 := fun t => c12616 h h7 h6 h5 _x32 _x22 h4 h3 _x35 _x37 _x25 t
  have h10 : ¬ p false 4 6 := fun t => c544 h _x3 _x1 h0 t _x19 h8
  exact c20 h h10 h9
theorem c13826 (_x42 : p true 5 6) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x5 : ¬ p false 0 5) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 3 5 := fun t => c707 h _x27 _x25 h2 h1 t _x42
  have h5 : ¬ p true 3 6 := fun t => c709 h h3 _x25 h2 h1 t _x42
  have h6 : ¬ p true 4 6 := fun t => c673 h h3 h0 h1 h2 t _x42
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h10 : ¬ p false 0 6 := fun t => c506 h t _x1 _x8 h7 _x19 h9
  have h11 : ¬ p false 0 4 := fun t => c540 h t _x1 _x11 h8 h7 _x19
  exact c916 h _x3 h11 _x5 h10 _x7 _x12 _x13 _x14
theorem c13827 (_x25 : p true 0 4) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c13772 h t _x5 _x15 _x37 _x29 _x7)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c13792 h t _x5 _x15 _x37 _x29 _x7)
  have h6 : ¬ p false 2 4 := fun t => c13802 h t h5 h4 h3 h2 _x15 h1 _x37 _x29 h0
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c13820 h t _x25 _x5 _x15 _x37 _x29 _x7)
  have h12 : ¬ p false 2 5 := fun t => c806 h h8 h10 h9 h11 t _x15
  have h13 : ¬ p false 2 3 := fun t => c860 h h8 h4 h11 h9 t _x15
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : ¬ p true 0 1 := fun t => c13824 h t h13 h12 h11 _x25 h6 h5 h4 _x5 h8 h1 h9 h10 _x7
  have h17 : ¬ p false 0 3 := fun t => c13825 h t h16 h15 h14 h11 _x25 h7 h5 h3 h2 h1 _x37 h0
  have h18 : ¬ p true 5 6 := fun t => c13826 h t h17 h13 h12 h11 _x25 h6 h5 _x5 h8 h1 h10 _x7
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 0 6 := fun t => c502 h t h5 h10 h9 h11 h19
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c916 h h17 t _x5 h20 _x7 h13 h6 h12)
  have h22 : ¬ p false 3 6 := fun t => c534 h h21 h5 h4 h19 t h9
  have h23 : ¬ p false 3 5 := fun t => c546 h h21 h5 h8 h19 t h9
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : p true 3 5 := Classical.byContradiction (fun t => c17 h h23 t)
  exact c711 h h1 _x25 h7 h14 h25 h24
theorem c13828 (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c13792 h t _x5 _x15 _x37 _x29 _x7)
  have h4 : ¬ p true 0 4 := fun t => c13827 h t _x5 _x15 _x37 _x29 _x7
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c178 h h5 h3 h1 _x15 t h2
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : ¬ p false 0 2 := fun t => c218 h h5 t _x15 h1 h8 h2
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c13772 h t _x5 _x15 _x37 _x29 _x7)
  have h15 : ¬ p false 2 4 := fun t => c13802 h t h3 h14 h13 h0 _x15 h12 _x37 _x29 h11
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h18 : ¬ p true 0 1 := fun t => c13805 h t _x19 _x5 _x15 _x37 _x29 _x7
  have h19 : ¬ p true 3 6 := fun t => c739 h h12 h13 h17 h16 h7 t
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h21 : ¬ p false 5 6 := fun t => c534 h h5 h3 h14 t h20 h2
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h23 : p false 3 5 := Classical.byContradiction (fun t => c1533 h h9 _x7 h6 h15 _x5 t _x19 h21)
  have h24 : ¬ p true 0 3 := fun t => c671 h h12 t h7 h16 h17 h22
  have h25 : ¬ p true 1 4 := fun t => c431 h h12 h10 h11 t h17 h22
  have h26 : ¬ p false 4 6 := fun t => c528 h h5 h3 h14 h23 h20 t
  have h27 : p true 4 6 := Classical.byContradiction (fun t => c20 h h26 t)
  have h28 : ¬ p true 1 5 := fun t => c491 h h12 h13 t h11 h16 h27
  have h29 : ¬ p true 3 5 := fun t => c735 h h12 h13 t h7 h16 h27
  exact c1243 h h18 h25 h28 h0 h24 _x37 h29 h19
theorem c13829 (_x42 : p true 5 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x27 : p true 0 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c385 h _x26 _x22 _x28 _x34 t _x42
  have h1 : ¬ p true 3 6 := fun t => c265 h _x26 _x22 _x28 _x33 t _x42
  have h2 : ¬ p true 3 5 := fun t => c263 h _x27 _x22 _x28 _x33 t _x42
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  exact c528 h _x4 _x1 _x10 h5 h4 h3
theorem c13830 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x26 : p true 0 5) (_x11 : p false 1 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 5 6 := fun t => c13829 h t _x22 _x33 _x4 _x34 _x1 _x10 _x26 _x27 _x28
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c534 h _x4 _x1 _x10 h1 t _x16
  have h3 : ¬ p false 3 5 := fun t => c546 h _x4 _x1 _x11 h1 t _x16
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h3 t)
  exact c267 h _x27 _x22 _x28 _x35 h5 h4
theorem c13831 (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c13772 h t _x5 _x15 _x37 _x29 _x7)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c13792 h t _x5 _x15 _x37 _x29 _x7)
  have h8 : ¬ p false 2 4 := fun t => c13802 h t h7 h6 h5 h3 _x15 h2 _x37 _x29 h0
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c13827 h t _x5 _x15 _x37 _x29 _x7
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c178 h h11 h7 h4 _x15 t h1
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c13828 h t _x5 _x15 _x37 _x29 _x7)
  have h16 : ¬ p false 2 5 := fun t => c806 h h4 h14 h1 h15 t _x15
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c13830 h t h17 h13 h11 h9 h7 h6 h5 h4 h2 h1 h0
  have h19 : ¬ p false 0 2 := fun t => c218 h h11 t _x15 h4 h14 h1
  have h20 : ¬ p false 0 6 := fun t => c566 h t _x3 h1 h15 h6 h4
  have h21 : ¬ p false 3 6 := fun t => c13644 h t h15 h11 h6 _x3 h7 _x15 h1 h14 _x7
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c1583 h h19 _x7 h12 h8 h20 h21 t _x21)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h24 : ¬ p false 3 5 := fun t => c544 h _x3 h7 h4 h22 h15 t
  have h25 : ¬ p true 1 5 := fun t => c371 h h2 h5 t h0 h13 h23
  have h26 : ¬ p true 4 5 := fun t => c739 h h2 h5 t h9 h13 h23
  have h27 : p true 3 5 := Classical.byContradiction (fun t => c17 h h24 t)
  have h28 : p true 4 6 := Classical.byContradiction (fun t => c1293 h h18 _x29 h25 h3 h10 _x37 h26 t)
  exact c735 h h2 h5 h27 h13 h9 h28
theorem c13832 (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c13772 h t _x5 _x15 _x37 _x29 _x7)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c13792 h t _x5 _x15 _x37 _x29 _x7)
  have h8 : ¬ p false 2 4 := fun t => c13802 h t h7 h6 h5 h3 _x15 h2 _x37 _x29 h0
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c13827 h t _x5 _x15 _x37 _x29 _x7
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c178 h h11 h7 h4 _x15 t h1
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c13828 h t _x5 _x15 _x37 _x29 _x7)
  have h16 : ¬ p false 2 5 := fun t => c806 h h4 h14 h1 h15 t _x15
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c13830 h t h17 h13 h11 h9 h7 h6 h5 h4 h2 h1 h0
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h20 : ¬ p false 0 3 := fun t => c13831 h t _x21 _x5 _x15 _x37 _x29 _x7
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p true 4 5 := fun t => c671 h h2 h21 h13 h9 t h19
  have h23 : ¬ p true 1 5 := fun t => c355 h h2 h21 h13 h0 t h19
  have h24 : ¬ p true 4 6 := fun t => c673 h h5 h21 h13 h9 t h19
  exact c1293 h h18 _x29 h23 h3 h10 _x37 h22 h24
theorem c13833 (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h0)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c13772 h t _x5 _x15 _x37 _x29 _x7)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c13792 h t _x5 _x15 _x37 _x29 _x7)
  have h9 : ¬ p false 2 4 := fun t => c13802 h t h8 h7 h6 h0 _x15 h2 _x37 _x29 h5
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c13827 h t _x5 _x15 _x37 _x29 _x7
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c178 h h12 h8 h1 _x15 t h3
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c13828 h t _x5 _x15 _x37 _x29 _x7)
  have h16 : ¬ p false 2 5 := fun t => c806 h h1 h4 h3 h15 t _x15
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c13830 h t h17 h14 h12 h10 h8 h7 h6 h1 h2 h3 h5
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c13832 h t _x5 _x15 _x37 _x29 _x7)
  have h20 : ¬ p false 0 3 := fun t => c548 h t h8 h1 h19 h15 h3
  have h21 : ¬ p false 3 6 := fun t => c534 h h12 h8 h7 h19 t h3
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h24 : ¬ p true 4 6 := fun t => c703 h h6 h22 h23 t h10 h17
  have h25 : ¬ p true 1 5 := fun t => c371 h h2 h6 t h5 h14 h23
  have h26 : ¬ p true 4 5 := fun t => c739 h h2 h6 t h10 h14 h23
  exact c1293 h h18 _x29 h25 h0 h11 _x37 h26 h24
theorem c13834 (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x26 : p true 0 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c13753 h _x13 _x1 t _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 2 5 := fun t => c352 h _x5 _x3 h2 h1 _x15 t
  have h4 : ¬ p false 0 2 := fun t => c13723 h t h3 _x13 _x1 h0 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28
  exact c13724 h _x21 _x3 h4 h3 _x13 _x1 h0 _x10 h1 _x15 _x27 h2 _x28
theorem c13835 (_x41 : p true 4 6) (_x40 : p true 4 5) (_x24 : p true 0 3) (_x25 : p true 0 4) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x22 : p true 0 1) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p true 2 5 := fun t => c387 h _x27 _x22 _x28 t _x40 _x41
  have h2 : ¬ p true 3 6 := fun t => c533 h _x24 _x22 h0 _x40 _x41 t
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  exact c13717 h h3 _x13 _x1 _x25 h4 _x10 _x11 _x15 _x27 _x37 _x29 _x28
theorem c13836 (_x14 : p false 2 5) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c810 h _x11 _x8 t _x14 _x13 _x20
  have h1 : ¬ p false 0 6 := fun t => c376 h t _x5 _x14 _x12 _x8 _x11
  exact c1068 h _x1 _x3 _x4 h1 _x10 h0 _x19 _x21
theorem c13837 (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c13753 h _x13 _x1 t _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 2 := fun t => c13723 h t _x14 _x13 _x1 h0 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28
  exact c13730 h _x21 _x3 h3 _x14 _x13 _x1 h0 _x10 h1 _x15 _x27 h2 _x28
theorem c13838 (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x33 : ¬ p true 2 3) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x26 : p true 0 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c13753 h _x13 _x1 t _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28)
  have h5 : ¬ p false 0 3 := fun t => c13834 h t _x1 _x10 _x13 _x21 _x26 _x5 _x32 _x15 _x27 _x37 _x29 _x28
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c13837 h t h5 _x1 _x10 _x13 _x21 _x26 _x32 _x15 _x27 _x37 _x29 _x28)
  have h7 : ¬ p false 4 5 := fun t => c806 h h1 h3 h2 t h6 _x15
  have h8 : ¬ p false 0 6 := fun t => c376 h t _x5 h6 h0 h3 h1
  have h9 : ¬ p false 0 4 := fun t => c13750 h _x33 h7 _x13 _x1 t _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c13743 h h7 t h9 h8 h5 _x13 h4 _x10 _x32 _x15 _x27 _x37 _x29 _x28)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c1068 h _x1 h5 h9 h8 _x10 t h7 _x21)
  exact c338 h _x5 h10 _x15 h1 h3 h11
theorem c13839 (_x10 : ¬ p false 1 5) (_x33 : ¬ p true 2 3) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x26 : p true 0 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c13838 h t _x10 _x33 _x13 _x21 _x26 _x5 _x32 _x15 _x27 _x37 _x29 _x28)
  have h5 : ¬ p false 0 3 := fun t => c180 h t h4 h1 _x15 _x13 h2
  have h6 : ¬ p false 0 6 := fun t => c158 h t h4 h3 h2 _x13 _x15
  have h7 : ¬ p false 2 5 := fun t => c38 h _x5 h4 h3 h2 _x13 t
  have h8 : ¬ p false 3 5 := fun t => c298 h _x5 h4 h1 _x15 h0 t
  have h9 : ¬ p false 0 4 := fun t => c178 h t h4 h1 _x15 h0 h2
  have h10 : ¬ p true 3 6 := fun t => c13771 h _x13 h4 t _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c1065 h t h5 h9 h6 _x10 h7 h8 _x21)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  exact c184 h h11 h4 h1 h12 h2 _x13
theorem c13840 (_x10 : p false 1 5) (_x13 : p false 2 4) (_x28 : p true 1 2) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c13781 h _x13 t _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28)
  exact c13802 h _x13 h0 _x10 _x26 _x32 _x15 _x27 _x37 _x29 _x28
theorem c13841 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x26 : p true 0 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 1 5 := fun t => c13840 h t _x13 _x28 _x26 _x32 _x15 _x27 _x37 _x29
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c13839 h h3 t _x13 _x21 _x26 _x5 _x32 _x15 _x27 _x37 _x29 _x28)
  have h6 : ¬ p true 0 3 := fun t => c355 h _x27 t h5 _x28 h4 h0
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c180 h h7 t h1 _x15 _x13 h2
  exact c13834 h h7 h8 h3 _x13 _x21 _x26 _x5 _x32 _x15 _x27 _x37 _x29 _x28
theorem c13842 (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 0 4 := fun t => c13759 h _x21 _x14 _x19 _x3 _x34 _x1 _x2 t _x10 _x11 _x15 _x27 _x8 _x28
  have h3 : ¬ p true 0 4 := fun t => c475 h _x27 t _x34 _x28 h1 h0
  exact c4 h h2 h3
theorem c13843 (_x21 : ¬ p false 5 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h1 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h8 : ¬ p false 2 4 := fun t => c13841 h t _x21 _x26 h0 h1 _x15 h3 _x37 _x29 h6
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c383 h h3 _x22 h6 h9 t h7
  have h11 : ¬ p true 4 6 := fun t => c385 h _x26 _x22 h6 h9 t h7
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : ¬ p false 2 5 := fun t => c806 h h2 h5 h4 h12 t _x15
  have h15 : ¬ p false 0 6 := fun t => c620 h t h0 h12 h4 h5 h2
  have h16 : ¬ p false 0 3 := fun t => c558 h h0 t h5 h2 h13 h12
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h14 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h19 : ¬ p true 1 4 := fun t => c395 h h3 _x22 t h9 h17 h7
  have h20 : ¬ p true 3 6 := fun t => c269 h h18 _x22 h6 h17 h7 t
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : ¬ p false 0 2 := fun t => c458 h h0 t _x15 h2 h21 h12
  have h24 : ¬ p false 0 1 := fun t => c538 h h0 t h2 h22 h4 h12
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c13842 h t h24 h23 h16 h14 h12 h9 _x21 h2 _x15 h3 h5 h6)
  have h26 : ¬ p false 2 3 := fun t => c860 h h2 h25 h12 h4 t _x15
  have h27 : ¬ p false 0 4 := fun t => c600 h h0 t h4 h22 h2 h25
  exact c931 h h24 h16 h27 h15 _x7 h26 h8 h14
theorem c13844 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 4 := fun t => c596 h _x5 t h2 h0 h1 _x21
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p false 1 5 := fun t => c804 h t h0 h2 _x13 _x15 _x21
  have h6 : ¬ p false 0 3 := fun t => c684 h _x5 t h2 _x13 _x15 _x21
  have h7 : ¬ p false 2 5 := fun t => c802 h h1 h0 h2 _x13 t _x21
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c13732 h t _x21 h9 h10 _x13 _x22 h4 h8 _x32 _x15 _x27 _x37 h0 _x28)
  have h12 : ¬ p true 4 6 := fun t => c13719 h t h9 h10 _x13 _x22 h4 h8 _x26 h1 _x15 _x27 h0 _x28
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 0 1 := fun t => c504 h _x5 t h0 h2 h13 _x21
  have h15 : ¬ p false 0 6 := fun t => c13731 h h11 t _x21 h12 h6 h7 _x13 h14 h4 h5 _x32 _x15 _x27 _x37 _x29 _x28
  exact c13722 h h11 h12 h6 h15 h3 h7 _x13 h14 h4 h5 _x32 _x15 _x27 _x37 _x29 _x28
theorem c13845 (_x31 : p true 1 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c13843 h t _x22 _x26 _x15 _x37 _x29 _x7)
  have h5 : ¬ p false 2 4 := fun t => c13844 h t h4 _x22 _x26 h3 h2 _x15 h1 _x37 _x29 h0
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 0 4 := fun t => c596 h h3 t h9 h7 h8 h4
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c491 h h1 _x26 _x31 h0 h6 t
  have h13 : ¬ p true 5 6 := fun t => c475 h h1 h11 h6 h0 _x31 t
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h15 : ¬ p true 4 5 := fun t => c13735 h t h12 h6 _x22 h11 _x31 h2 h1 _x37 _x29 h0
  have h16 : ¬ p false 0 1 := fun t => c504 h h3 t h7 h9 h14 h4
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p false 2 5 := fun t => c806 h h8 h7 h9 h17 t _x15
  have h19 : ¬ p false 0 6 := fun t => c620 h t h3 h17 h9 h7 h8
  have h20 : ¬ p false 0 3 := fun t => c558 h h3 t h7 h8 h14 h17
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c931 h h16 h20 h10 h19 _x7 t h5 h18)
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h24 : ¬ p false 1 4 := fun t => c800 h t h7 h22 _x15 h4 h17
  have h25 : ¬ p true 3 5 := fun t => c127 h h11 h23 t _x31 h0 h6
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h27 : p true 2 3 := Classical.byContradiction (fun t => c13739 h t h25 h17 h12 h13 h11 _x31 h2 _x15 h1 _x37 _x29)
  exact c121 h h11 h23 h27 h21 _x31 h26
theorem c13846 (_x3 : p false 0 3) (_x10 : p false 1 5) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c352 h _x5 _x3 _x8 _x11 _x15 t
  have h1 : ¬ p false 4 6 := fun t => c568 h _x5 _x3 _x16 t _x11 _x10
  have h2 : ¬ p false 1 4 := fun t => c564 h _x5 _x3 _x16 t _x11 _x21
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  exact c495 h _x27 _x26 h3 _x28 h5 h4
theorem c13847 (_x14 : p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x22 : p true 0 1) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : ¬ p false 4 6 := fun t => c808 h _x10 _x8 _x16 t _x15 _x14
  have h3 : ¬ p false 4 5 := fun t => c806 h _x11 _x8 _x16 t _x14 _x15
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h5 : ¬ p true 3 6 := fun t => c149 h h0 _x22 _x28 h1 h4 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c342 h _x5 t _x15 h6 _x8 _x10
  have h8 : ¬ p false 1 4 := fun t => c840 h _x10 t _x16 h6 _x15 _x14
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c1029 h _x1 h7 _x3 t h8 _x13 h3 h2)
  have h11 : ¬ p true 2 3 := fun t => c235 h _x27 h0 t _x28 h9 h4
  have h12 : ¬ p false 2 3 := fun t => c372 h h10 _x5 _x10 _x8 t _x15
  exact c12 h h12 h11
theorem c13848 (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x10 : p false 1 5) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 6 := fun t => c620 h t _x5 _x19 _x16 _x8 _x11
  have h1 : ¬ p false 2 3 := fun t => c860 h _x11 _x10 _x19 _x16 t _x15
  exact c931 h _x1 _x3 _x4 h0 _x7 h1 _x13 _x14
theorem c13849 (_x1 : ¬ p false 0 1) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c13843 h t _x22 _x26 _x15 _x37 _x29 _x7)
  have h8 : ¬ p true 1 5 := fun t => c13845 h t _x22 _x26 _x15 _x37 _x29 _x7
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c13846 h t h9 h7 _x26 h6 h5 _x15 h3 h2 h1 h0
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p false 2 4 := fun t => c13844 h t h7 _x22 _x26 h6 h4 _x15 h3 _x37 _x29 h0
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p false 0 4 := fun t => c596 h h6 t h2 h1 h5 h7
  have h15 : ¬ p false 2 5 := fun t => c13847 h t _x1 h10 h9 h12 _x22 h6 h5 _x15 h3 h2 h1 h0
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p false 4 5 := fun t => c13848 h t h15 _x1 h10 h9 h12 h14 h6 h5 _x15 h2 h1 _x7
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c383 h h3 _x22 h0 h13 h18 t
  have h20 : ¬ p true 4 6 := fun t => c387 h h3 _x22 h0 h16 h18 t
  have h21 : ¬ p true 3 5 := fun t => c29 h h11 _x22 h0 h13 h18 t
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c13784 h t h21 h20 h19 h18 h9 _x26 h4 _x15 h3 _x37 _x29 h0)
  have h24 : ¬ p false 0 6 := fun t => c610 h t h6 h9 h1 h2 h22
  have h25 : ¬ p false 2 3 := fun t => c12265 h t h23 h11 h5 h7 h2 _x26 _x15 h9 h0
  exact c931 h _x1 h10 h14 h24 _x7 h25 h12 h15
theorem c13850 (_x22 : p true 0 1) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h1 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c13843 h t _x22 _x26 _x15 _x37 _x29 _x7)
  have h8 : ¬ p false 2 4 := fun t => c13844 h t h7 _x22 _x26 h0 h1 _x15 h3 _x37 _x29 h6
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c13845 h t _x22 _x26 _x15 _x37 _x29 _x7
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 0 3 := fun t => c13846 h t h11 h7 _x26 h0 h2 _x15 h3 h4 h5 h6
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c13849 h t _x22 _x26 _x15 _x37 _x29 _x7)
  have h15 : ¬ p false 4 6 := fun t => c504 h h0 h14 h5 h4 t h7
  have h16 : ¬ p false 2 3 := fun t => c276 h h0 h14 h5 t _x15 h7
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : ¬ p true 3 6 := fun t => c149 h h13 _x22 h6 h9 h17 t
  have h20 : ¬ p true 1 4 := fun t => c235 h h3 h13 h18 h6 t h17
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  exact c516 h h0 h14 h22 h4 h21 h7
theorem c13851 (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p true 0 1 := fun t => c13850 h t _x26 _x15 _x37 _x29 _x7
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h1)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h4 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : ¬ p false 2 4 := fun t => c13841 h t _x21 _x26 h3 h4 _x15 h6 _x37 _x29 h9
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c491 h h6 _x26 h0 h9 h12 t
  have h14 : ¬ p true 0 4 := fun t => c475 h h6 t h12 h9 h0 h10
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : ¬ p false 0 2 := fun t => c160 h t h2 h8 h7 h15 _x15
  have h18 : ¬ p false 3 5 := fun t => c542 h h3 h2 h5 h15 h7 t
  have h19 : ¬ p false 2 3 := fun t => c178 h h16 h2 h5 _x15 t h7
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1532 h h17 _x7 h19 h11 _x10 h18 t _x21)
  have h23 : ¬ p true 3 6 := fun t => c315 h h6 h20 h9 h0 h21 t
  have h24 : ¬ p false 3 6 := fun t => c538 h h3 h2 h5 t h7 h22
  exact c18 h h24 h23
theorem c13852 (_x10 : ¬ p false 1 5) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c13850 h t _x26 _x15 _x37 _x29 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h3 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c13851 h t _x10 _x26 _x15 _x37 _x29 _x7)
  have h11 : ¬ p false 0 4 := fun t => c596 h h2 t h6 h7 h4 h10
  have h12 : ¬ p false 4 6 := fun t => c504 h h2 h1 h7 h6 t h10
  have h13 : ¬ p false 2 3 := fun t => c276 h h2 h1 h7 t _x15 h10
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h17 : ¬ p true 2 4 := fun t => c491 h h5 _x26 h9 h8 t h15
  have h18 : ¬ p true 3 6 := fun t => c371 h h5 _x26 h9 h8 h16 t
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  exact c13744 h h19 h1 h14 h20 _x10 h3 _x15 h5 _x37 _x29 h8
theorem c13853 (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x13 : ¬ p false 2 4) (_x10 : p false 1 5) (_x22 : ¬ p true 0 1) (_x26 : p true 0 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 2 5 := fun t => c352 h _x5 _x3 _x8 h3 _x15 t
  have h7 : ¬ p false 2 3 := fun t => c360 h _x5 _x3 t _x15 h3 _x10
  have h8 : ¬ p false 4 6 := fun t => c568 h _x5 _x3 h4 t h3 _x10
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h12 : ¬ p true 1 4 := fun t => c495 h _x27 _x26 h9 h5 t h11
  have h13 : ¬ p true 0 3 := fun t => c673 h _x26 t h10 h1 h11 h0
  have h14 : ¬ p true 3 5 := fun t => c735 h _x27 _x26 t h10 h1 h11
  have h15 : ¬ p true 1 5 := fun t => c491 h _x27 _x26 t h5 h1 h11
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c1243 h _x22 h12 h15 _x32 h13 _x37 h14 t)
  have h19 : ¬ p false 0 2 := fun t => c220 h _x3 t _x15 h3 h16 h4
  have h20 : ¬ p false 0 6 := fun t => c616 h t _x5 h17 h4 h16 h3
  have h21 : ¬ p true 4 5 := fun t => c739 h _x27 _x26 t h1 h10 h18
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c1573 h h19 _x7 _x13 h6 h20 t h8 _x21)
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h21)
  exact c538 h _x5 h2 h3 h22 h4 h23
theorem c13854 (_x41 : p true 4 6) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x22 : ¬ p true 0 1) (_x26 : p true 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c13840 h _x10 t _x28 _x26 _x32 _x15 _x27 _x37 _x29
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p true 2 3 := fun t => c673 h _x26 _x24 t h1 _x41 _x42
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c860 h h3 _x10 t h4 h6 _x15
  have h8 : ¬ p false 0 4 := fun t => c178 h t h2 h3 _x15 h6 h4
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  exact c13814 h _x42 _x41 _x24 _x22 h9 h10 h1 _x26 _x32 _x15 _x27 _x37 _x29 _x28
theorem c13855 (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x2 : ¬ p false 0 2) (_x6 : ¬ p false 0 6) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x1 : p false 0 1) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) : False := by
  have h0 : ¬ p false 4 5 := fun t => c860 h _x11 _x10 t _x16 _x12 _x15
  have h1 : ¬ p false 0 4 := fun t => c178 h t _x1 _x11 _x15 _x12 _x16
  exact c1062 h _x2 _x3 h1 _x6 _x14 _x17 h0 _x21
theorem c13856 (_x21 : ¬ p false 5 6) (_x26 : p true 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h1 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c13852 h t _x26 _x15 _x37 _x29 _x7)
  have h4 : ¬ p false 2 4 := fun t => c13840 h h3 t h2 _x26 h1 _x15 h0 _x37 _x29
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c13850 h t _x26 _x15 _x37 _x29 _x7
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : ¬ p false 0 3 := fun t => c13853 h t _x21 h4 h3 h6 _x26 h8 h1 _x15 h0 _x37 h11 _x7
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c13854 h t h14 h12 h3 h6 _x26 h1 _x15 h0 _x37 _x29 h2
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 2 5 := fun t => c808 h h3 h11 h10 h16 _x15 t
  have h18 : ¬ p false 0 6 := fun t => c610 h t h8 h3 h11 h10 h16
  have h19 : ¬ p false 0 2 := fun t => c160 h t h7 h11 h10 h16 _x15
  have h20 : ¬ p false 3 5 := fun t => c542 h h8 h7 h9 h16 h10 t
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h22 : ¬ p false 2 3 := fun t => c13855 h t h20 h19 h18 h17 h13 _x21 h3 h7 h9 _x15 h10
  have h23 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h24 : ¬ p true 0 4 := fun t => c707 h h0 t h5 h23 h21 h12
  have h25 : ¬ p true 1 5 := fun t => c355 h h0 h14 h23 h2 t h12
  have h26 : ¬ p true 4 5 := fun t => c671 h h0 h14 h23 h5 t h12
  exact c1293 h h6 _x29 h25 h1 h24 _x37 h26 h15
theorem c13857 (_x26 : p true 0 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h1 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 1 := fun t => c13850 h t _x26 _x15 _x37 _x29 _x7
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c13852 h t _x26 _x15 _x37 _x29 _x7)
  have h10 : ¬ p false 2 4 := fun t => c13840 h h9 t h6 _x26 h1 _x15 h3 _x37 _x29
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c13856 h t _x26 _x15 _x37 _x29 _x7)
  have h13 : ¬ p false 4 6 := fun t => c504 h h0 h8 h5 h4 t h12
  have h14 : ¬ p false 2 3 := fun t => c276 h h0 h8 h5 t _x15 h12
  have h15 : ¬ p false 0 3 := fun t => c13846 h t h9 h12 _x26 h0 h2 _x15 h3 h4 h5 h6
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h19 : ¬ p true 5 6 := fun t => c673 h _x26 h18 h17 h11 h16 t
  have h20 : ¬ p true 3 5 := fun t => c735 h h3 _x26 t h17 h11 h16
  have h21 : ¬ p true 1 4 := fun t => c235 h h3 h18 h17 h6 t h16
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h20)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : ¬ p false 0 2 := fun t => c338 h h0 t _x15 h2 h5 h22
  have h25 : ¬ p false 3 6 := fun t => c516 h h0 h8 h23 h4 t h12
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h24 t)
  have h27 : p true 3 6 := Classical.byContradiction (fun t => c18 h h25 t)
  exact c12646 h h11 h19 _x29 h21 h18 h20 h7 h1 h27 h17 h26 h16
theorem c13858 (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p false 2 5 := fun t => c352 h _x5 _x3 _x8 _x11 _x15 t
  have h3 : ¬ p false 0 4 := fun t => c232 h t _x3 _x8 _x11 _x15 _x13
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h6 : ¬ p true 4 6 := fun t => c389 h h5 h0 _x28 h4 h1 t
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c13724 h _x21 _x3 t h2 _x13 _x1 h5 _x10 _x11 _x15 _x27 _x8 _x28)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  exact c216 h _x3 h7 _x13 h8 _x11 _x8
theorem c13859 (_x14 : p false 2 5) (_x41 : p true 4 6) (_x24 : p true 0 3) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x42 : p true 5 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t _x28 h0 _x42
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 4 5 := fun t => c806 h _x11 h5 h4 t _x14 _x15
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h8 : ¬ p false 0 4 := fun t => c13482 h _x14 t _x5 h2 _x24 _x42 h7 h3 _x15 h4 h5
  have h9 : ¬ p true 0 4 := fun t => c13835 h _x41 h7 _x24 t _x1 _x10 _x13 h3 _x11 _x15 _x27 _x37 _x29 _x28
  exact c4 h h8 h9
theorem c13860 (_x41 : p true 4 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 0 3 := fun t => c13858 h t _x1 _x13 _x21 _x10 _x5 _x11 _x15 _x27 h2 _x28
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c355 h _x27 h4 t _x28 h1 h0
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 2 5 := fun t => c13859 h t _x41 h4 _x1 _x13 h0 _x10 _x5 _x11 _x15 _x27 _x37 _x29 _x28
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c269 h h4 h7 _x28 h10 h0 t
  have h12 : ¬ p true 0 4 := fun t => c389 h t h7 _x28 h10 h0 _x41
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : ¬ p false 3 5 := fun t => c712 h _x5 h14 _x13 _x15 h13 t
  have h16 : ¬ p false 0 2 := fun t => c218 h h14 t _x15 _x11 h2 h8
  have h17 : ¬ p false 0 6 := fun t => c256 h t h14 _x13 h6 h2 _x11
  exact c1080 h _x1 h16 h3 h17 _x10 h9 h15 _x21
theorem c13861 (_x14 : p false 2 5) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h3 : ¬ p false 4 5 := fun t => c806 h _x11 _x8 _x16 t _x14 _x15
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c13836 h _x14 _x20 t h3 _x3 _x1 _x10 _x12 _x13 _x21 _x5 _x11 _x8)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  exact c13482 h _x14 h4 _x5 _x12 h0 h2 h5 h1 _x15 _x16 _x8
theorem c13862 (_x4 : ¬ p false 0 4) (_x14 : ¬ p false 2 5) (_x3 : ¬ p false 0 3) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c13729 h _x4 _x21 _x3 t _x14 _x13 _x1 _x10 _x11 _x15 _x8)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c13721 h _x21 _x3 t _x4 _x14 _x13 _x1 _x10 _x11 _x15 _x8)
  exact c214 h h1 h0 _x13 _x16 _x8 _x11
theorem c13863 (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : ¬ p false 0 3 := fun t => c13858 h t _x1 _x13 _x21 _x10 _x5 _x11 _x15 _x27 h3 _x28
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c355 h _x27 h6 t _x28 h1 h0
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p true 4 6 := fun t => c13860 h t _x1 _x13 _x21 _x10 _x5 _x11 _x15 _x27 _x37 _x29 _x28
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c13861 h t h10 h8 h5 _x1 _x13 _x21 _x10 _x5 _x11 _x15 h2 h3
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c269 h h6 h4 _x28 h12 h0 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c13862 h t h11 h5 _x1 _x13 _x21 _x10 _x11 _x15 h2 h3)
  have h16 : ¬ p false 3 5 := fun t => c712 h _x5 h15 _x13 _x15 h14 t
  have h17 : ¬ p false 0 2 := fun t => c218 h h15 t _x15 _x11 h3 h2
  have h18 : ¬ p false 0 6 := fun t => c256 h t h15 _x13 h8 h3 _x11
  exact c1080 h _x1 h17 h5 h18 _x10 h11 h16 _x21
theorem c13864 (_x13 : p false 2 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c13863 h t _x13 _x21 _x10 _x5 h2 _x15 _x27 _x37 _x29 _x28)
  have h6 : ¬ p false 0 3 := fun t => c180 h t h5 h2 _x15 _x13 h3
  have h7 : ¬ p false 2 5 := fun t => c38 h _x5 h5 h4 h3 _x13 t
  have h8 : ¬ p false 4 5 := fun t => c418 h _x5 h5 h2 _x15 _x13 t
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h12 : ¬ p true 2 3 := fun t => c355 h _x27 h9 t _x28 h1 h0
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c298 h _x5 h5 h2 _x15 h13 t
  have h15 : ¬ p false 0 4 := fun t => c178 h t h5 h2 _x15 h13 h3
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2460 h h15 h6 t h8 h14 _x21 h7 _x15 h3 _x13 h4)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : ¬ p false 4 6 := fun t => c160 h h17 h5 h4 h3 t _x15
  have h20 : ¬ p false 3 6 := fun t => c184 h h17 h5 h2 t h3 _x13
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h23 : ¬ p true 0 1 := fun t => c389 h h18 t _x28 h10 h0 h21
  exact c13797 h h22 h12 h21 h23 h11 h18 h16 h0 h9 _x32 _x27 _x29 _x28
theorem c13865 (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x34 : p true 2 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p true 0 4 := fun t => c475 h _x27 t _x34 _x28 h0 h1
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : ¬ p true 1 4 := fun t => c443 h _x27 h4 _x34 t h0 h1
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c472 h _x5 h3 h6 _x11 _x15 t
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 4 5 := fun t => c383 h _x27 h8 _x28 _x34 t h1
  have h10 : ¬ p true 4 6 := fun t => c417 h h4 h8 h0 h1 t _x34
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c13759 h _x21 h7 h11 t _x34 _x1 _x2 h3 _x10 _x11 _x15 _x27 _x8 _x28)
  exact c558 h _x5 h13 _x8 _x11 h12 h11
theorem c13866 (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p false 2 4 := fun t => c13864 h t _x21 _x10 h1 h2 _x15 h4 _x37 _x29 h7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c475 h h4 t h10 h7 h0 h8
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c218 h h12 t _x15 h3 h6 h5
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c443 h h4 h14 h10 t h0 h8
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c13865 h t h13 h10 _x21 _x10 h1 h3 _x15 h4 h6 h7)
  have h18 : ¬ p false 2 3 := fun t => c178 h h12 h17 h3 _x15 t h5
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c355 h h4 t h19 h7 h0 h8
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c13658 h h16 t h12 h0 h1 h21 h17 _x15 h4 h5 h6 _x7
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c1532 h h13 _x7 h18 h9 _x10 t h22 _x21)
  have h25 : ¬ p true 4 6 := fun t => c435 h h4 h14 h7 h0 h23 t
  have h26 : ¬ p false 4 6 := fun t => c542 h h1 h17 h3 t h5 h24
  exact c20 h h26 h25
theorem c13867 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p false 2 5 := fun t => c802 h h1 h2 h0 _x13 t _x21
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c13732 h t _x21 h5 h4 _x13 h8 h6 h7 _x32 _x15 _x27 _x37 h2 _x28)
  have h10 : ¬ p true 4 6 := fun t => c13835 h t h9 h5 h6 _x1 _x10 _x13 h8 h1 _x15 _x27 _x37 _x29 _x28
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c13722 h h9 h10 _x3 t _x4 h3 _x13 _x1 h6 _x10 _x32 _x15 _x27 _x37 _x29 _x28)
  exact c13731 h h9 h11 _x21 h10 _x3 h3 _x13 _x1 h6 _x10 _x32 _x15 _x27 _x37 _x29 _x28
theorem c13868 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x10 : ¬ p false 1 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 4 := fun t => c596 h _x5 t h2 h0 h1 _x21
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 0 3 := fun t => c684 h _x5 t h2 _x13 _x15 _x21
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c13867 h t h6 _x13 h3 _x21 _x10 _x32 _x15 _x27 _x37 _x29 _x28)
  have h9 : ¬ p false 4 5 := fun t => c418 h _x5 h8 h1 _x15 _x13 t
  have h10 : ¬ p false 2 3 := fun t => c276 h _x5 h8 h0 t _x15 _x21
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  exact c117 h h4 h7 h12 _x28 h5 h11
theorem c13869 (_x3 : p false 0 3) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x25 : p true 0 4) (_x31 : p true 1 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 2 5 := fun t => c352 h _x5 _x3 h1 h0 _x15 t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 4 6 := fun t => c407 h _x27 _x22 _x31 h3 _x34 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 4 5 := fun t => c13735 h t h4 _x34 _x22 _x25 _x31 _x32 _x27 _x37 _x29 _x28
  have h7 : ¬ p false 4 5 := fun t => c558 h _x5 _x3 h1 h0 h5 t
  exact c19 h h7 h6
theorem c13870 (_x41 : p true 4 6) (_x23 : p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c407 h _x27 _x22 _x31 t _x34 _x41
  have h1 : ¬ p true 4 5 := fun t => c435 h _x27 _x23 _x28 _x31 t _x41
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  exact c806 h _x11 _x8 _x16 h3 h2 _x15
theorem c13871 (_x1 : ¬ p false 0 1) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c13866 h t _x10 _x15 _x37 _x29 _x7)
  have h8 : ¬ p false 0 4 := fun t => c596 h h6 t h5 h2 h4 h7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : ¬ p false 2 4 := fun t => c13868 h t h7 _x10 h6 h3 _x15 h10 _x37 _x29 h1
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c475 h h10 h9 h12 h1 h0 t
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : ¬ p false 0 3 := fun t => c13869 h t h14 h12 h9 h0 h6 h3 _x15 h10 _x37 _x29 h1
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c127 h h9 h16 t h0 h1 h12
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h19 : ¬ p false 0 2 := fun t => c338 h h6 t _x15 h4 h2 h18
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : ¬ p true 4 6 := fun t => c13870 h t h20 h14 h12 h0 h4 _x15 h10 h5 h2 h1
  have h22 : ¬ p true 4 5 := fun t => c13735 h t h21 h12 h14 h9 h0 h3 h10 _x37 _x29 h1
  have h23 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h22)
  have h24 : ¬ p false 2 5 := fun t => c806 h h4 h2 h5 h23 t _x15
  have h25 : ¬ p false 0 6 := fun t => c620 h t h6 h23 h5 h2 h4
  have h26 : p true 2 3 := Classical.byContradiction (fun t => c13739 h t h17 h23 h21 h13 h9 h0 h3 _x15 h10 _x37 _x29)
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h h24 t)
  have h28 : p false 2 3 := Classical.byContradiction (fun t => c931 h _x1 h15 h8 h25 _x7 t h11 h24)
  have h29 : ¬ p true 1 4 := fun t => c121 h h9 h16 h26 h27 h0 t
  have h30 : ¬ p false 1 4 := fun t => c844 h h4 t h23 h18 h28 _x15
  exact c9 h h30 h29
theorem c13872 (_x3 : p false 0 3) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x31 : p true 1 5) (_x26 : ¬ p true 0 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 h0 t _x15 _x21
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p false 4 6 := fun t => c504 h _x5 _x1 h0 h3 t _x21
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h7 : ¬ p false 0 4 := fun t => c596 h _x5 t h3 h0 h6 _x21
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c475 h _x27 h8 _x34 _x28 _x31 t
  have h10 : ¬ p false 2 5 := fun t => c352 h _x5 _x3 h0 h6 _x15 t
  have h11 : ¬ p false 4 5 := fun t => c548 h _x3 _x1 h6 _x21 t h3
  have h12 : ¬ p true 0 1 := fun t => c13869 h _x3 t _x34 h8 _x31 _x5 _x32 _x15 _x27 _x37 _x29 _x28
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h15 : ¬ p true 0 3 := fun t => c117 h h8 t h2 _x28 _x31 h14
  have h16 : ¬ p true 3 6 := fun t => c723 h _x27 h8 h14 h13 h2 t
  have h17 : ¬ p true 2 6 := fun t => c483 h _x27 h8 h14 _x31 _x28 t
  have h18 : ¬ p true 0 2 := fun t => c435 h _x27 t _x28 _x31 h14 h5
  exact c1155 h h12 h18 h15 _x26 _x32 h17 h16 h9
theorem c13873 (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c13857 h t _x15 _x37 _x29 _x7
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c13866 h t _x10 _x15 _x37 _x29 _x7)
  have h10 : ¬ p false 0 4 := fun t => c596 h h1 t h5 h6 h3 h9
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p false 2 4 := fun t => c13868 h t h9 _x10 h1 h2 _x15 h4 _x37 _x29 h7
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c475 h h4 h11 h13 h7 h8 t
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c13871 h t _x10 _x15 _x37 _x29 _x7)
  have h16 : ¬ p false 4 6 := fun t => c504 h h1 h15 h6 h5 t h9
  have h17 : ¬ p false 2 3 := fun t => c276 h h1 h15 h6 t _x15 h9
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : ¬ p false 0 3 := fun t => c13872 h t h15 h13 h9 h8 h0 h1 h2 _x15 h4 _x37 _x29 h7
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  have h22 : ¬ p true 3 5 := fun t => c127 h h11 h21 t h8 h7 h13
  have h23 : ¬ p true 4 5 := fun t => c117 h h11 h21 h19 h7 h8 t
  have h24 : ¬ p true 1 4 := fun t => c235 h h4 h21 h19 h7 t h18
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h22)
  have h26 : p true 0 1 := Classical.byContradiction (fun t => c1343 h t _x29 h24 h2 h0 h22 h23 h14)
  have h27 : ¬ p false 0 2 := fun t => c338 h h1 t _x15 h3 h6 h25
  have h28 : ¬ p true 0 2 := fun t => c13870 h h18 t h26 h13 h8 h3 _x15 h4 h5 h6 h7
  exact c2 h h27 h28
theorem c13874 (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p false 3 5 := fun t => c856 h h0 _x10 t _x16 _x13 _x15
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h3 : ¬ p false 0 4 := fun t => c480 h _x5 t _x13 _x15 h0 _x10
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 5 6 := fun t => c804 h _x10 h5 _x16 _x13 _x15 t
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 _x16 h5 _x10
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 2 3 := fun t => c263 h _x27 h9 _x28 t h2 h7
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c860 h h0 _x10 t _x16 h11 _x15
  have h13 : ¬ p false 0 6 := fun t => c372 h t _x5 _x10 h5 h11 _x15
  have h14 : ¬ p false 0 3 := fun t => c360 h _x5 t h11 _x15 h0 _x10
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c1077 h _x1 h8 h14 h13 t h1 h12 h6)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h18 : ¬ p true 2 6 := fun t => c393 h h4 h9 _x28 t h7 h15
  have h19 : ¬ p false 4 6 := fun t => c808 h _x10 h5 _x16 t _x15 h16
  have h20 : ¬ p true 1 5 := fun t => c13778 h h16 t h4 _x13 h9 _x10 h0 _x15 _x16 h5
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  exact c12254 h _x32 h4 _x16 h2 h17 h16 h20 h18 _x10 h9 h21 _x28 _x29
theorem c13875 (_x13 : p false 2 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 5 6 := fun t => c804 h _x10 h1 _x16 _x13 _x15 t
  have h3 : ¬ p false 0 2 := fun t => c94 h _x5 t _x13 _x16 h1 _x10
  have h4 : ¬ p false 0 4 := fun t => c480 h _x5 t _x13 _x15 h0 _x10
  have h5 : ¬ p false 3 5 := fun t => c856 h h0 _x10 t _x16 _x13 _x15
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c13874 h t _x13 _x10 _x5 _x32 _x15 _x27 _x16 _x29 _x28)
  have h7 : ¬ p false 0 3 := fun t => c180 h t h6 h0 _x15 _x13 _x16
  have h8 : ¬ p false 2 5 := fun t => c38 h _x5 h6 h1 _x16 _x13 t
  have h9 : ¬ p false 4 5 := fun t => c418 h _x5 h6 h0 _x15 _x13 t
  exact c2460 h h4 h7 h3 h9 h5 h2 h8 _x15 _x16 _x13 h1
theorem c13876 (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x21 : ¬ p false 5 6) (_x13 : ¬ p false 2 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c568 h _x5 _x3 _x16 t _x11 _x10
  have h1 : ¬ p false 3 6 := fun t => c578 h _x5 _x3 t _x11 _x9 _x19
  exact c1583 h _x2 _x7 _x12 _x13 _x6 h1 h0 _x21
theorem c13877 (_x21 : ¬ p false 5 6) (_x1 : ¬ p false 0 1) (_x13 : ¬ p false 2 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 4 5 := fun t => c383 h _x27 h0 h2 h1 t h3
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c806 h _x11 _x8 _x16 h5 t _x15
  have h7 : ¬ p false 0 6 := fun t => c620 h t _x5 h5 _x16 _x8 _x11
  have h8 : ¬ p false 2 3 := fun t => c860 h _x11 _x10 h5 _x16 t _x15
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : ¬ p true 1 4 := fun t => c395 h _x27 h0 t h1 h9 h3
  have h12 : ¬ p true 3 5 := fun t => c263 h _x27 h0 h2 h10 t h3
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h15 : ¬ p false 0 2 := fun t => c458 h _x5 t _x15 _x11 h13 h5
  have h16 : ¬ p false 0 3 := fun t => c13876 h t h15 h13 h8 h7 h5 _x21 _x13 _x10 _x5 _x11 _x16 _x7
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c13848 h h5 h6 _x1 h16 _x10 _x13 t _x5 _x11 _x15 _x16 _x8 _x7)
  have h19 : ¬ p false 3 6 := fun t => c600 h _x5 h18 _x16 t _x11 _x10
  have h20 : ¬ p false 4 6 := fun t => c606 h _x5 h18 t _x11 _x8 h14
  exact c13711 h h20 h8 h15 h6 _x13 h18 h19 _x10 _x5 h17 _x16 _x8 _x7
theorem c13878 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x22 : p true 0 1) (_x10 : p false 1 5) (_x26 : ¬ p true 0 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 0 4 := fun t => c596 h _x5 t h2 h0 h1 _x21
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p false 2 4 := fun t => c13875 h t _x10 _x5 _x32 _x15 _x27 h2 _x29 _x28
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p false 2 5 := fun t => c352 h _x5 _x3 h0 h1 _x15 t
  have h8 : ¬ p false 2 3 := fun t => c360 h _x5 _x3 t _x15 h1 _x10
  have h9 : ¬ p false 4 6 := fun t => c568 h _x5 _x3 h2 t h1 _x10
  have h10 : ¬ p false 1 4 := fun t => c564 h _x5 _x3 h2 t h1 _x21
  have h11 : ¬ p true 1 5 := fun t => c13869 h _x3 _x22 h6 h4 t _x5 _x32 _x15 _x27 _x37 _x29 _x28
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h16 : ¬ p true 3 6 := fun t => c145 h h4 _x22 _x28 h13 t h14
  have h17 : ¬ p true 5 6 := fun t => c389 h h4 _x22 _x28 h12 t h14
  have h18 : ¬ p true 4 5 := fun t => c387 h _x27 _x22 _x28 h12 t h14
  have h19 : ¬ p true 0 3 := fun t => c235 h _x27 t h13 _x28 h15 h14
  exact c1699 h h19 _x29 _x37 h16 _x26 h11 h18 h17
theorem c13879 (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c13873 h t _x15 _x37 _x29 _x7)
  have h6 : ¬ p false 2 4 := fun t => c13875 h t h5 h4 h3 _x15 h2 h1 _x29 h0
  have h7 : ¬ p true 0 5 := fun t => c13857 h t _x15 _x37 _x29 _x7
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c13877 h t _x1 h6 h5 h4 h8 _x15 h2 h1 h9 _x7)
  have h12 : ¬ p false 0 4 := fun t => c596 h h4 t h1 h9 h8 h11
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p false 0 3 := fun t => c13878 h t h11 h10 h5 h7 h4 h3 _x15 h2 _x37 _x29 h0
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h16 : ¬ p false 2 5 := fun t => c13847 h t _x1 h14 h5 h6 h10 h4 h8 _x15 h2 h1 h9 h0
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h16 t)
  have h18 : ¬ p false 4 5 := fun t => c13848 h t h16 _x1 h14 h5 h6 h12 h4 h8 _x15 h1 h9 _x7
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h20 : ¬ p true 4 6 := fun t => c387 h h2 h10 h0 h17 h19 t
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h22 : ¬ p false 0 6 := fun t => c610 h t h4 h5 h9 h1 h21
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c931 h _x1 h14 h12 h22 _x7 t h6 h16)
  have h24 : ¬ p false 1 4 := fun t => c836 h h5 t h1 h23 _x15 h11
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h26 : ¬ p true 2 6 := fun t => c399 h h2 h10 h25 h19 h17 t
  have h27 : ¬ p true 2 3 := fun t => c55 h h15 h10 h25 h19 h17 t
  exact c13720 h h25 h27 h26 h20 h15 h17 h13 h3 h2 _x37 _x29 h0
theorem c13880 (_x22 : p true 0 1) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c13873 h t _x15 _x37 _x29 _x7)
  have h5 : ¬ p false 4 6 := fun t => c568 h h0 _x3 h1 t h3 h4
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : ¬ p false 2 5 := fun t => c352 h h0 _x3 h7 h3 _x15 t
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h8 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c13879 h t _x15 _x37 _x29 _x7)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h14 : ¬ p false 2 4 := fun t => c13875 h t h4 h0 h2 _x15 h13 h1 _x29 h12
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 4 5 := fun t => c383 h h13 _x22 h12 h15 t h10
  have h17 : ¬ p true 0 4 := fun t => c389 h t _x22 h12 h9 h10 h6
  have h18 : ¬ p true 1 5 := fun t => c407 h h13 _x22 t h9 h15 h6
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h21 : ¬ p false 0 6 := fun t => c12280 h _x37 h0 h8 h18 _x15 h4 _x22 h5 _x7 _x29 t
  have h22 : ¬ p false 3 6 := fun t => c538 h h0 h11 h3 t h1 h19
  exact c13679 h _x21 h21 h22 h14 h19 h20 h4 h0 _x3 h11 _x15 h7 _x7
theorem c13881 (_x25 : p true 0 4) (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c475 h _x27 _x25 _x34 _x28 t _x42
  have h1 : ¬ p true 1 4 := fun t => c467 h _x27 _x25 t _x28 _x35 _x42
  have h2 : ¬ p true 3 5 := fun t => c707 h _x27 _x25 _x34 _x33 t _x42
  have h3 : ¬ p true 3 6 := fun t => c723 h _x27 _x25 _x40 _x35 _x33 t
  exact c12616 h h3 h2 h1 _x32 _x22 h0 _x42 _x35 _x37 _x25 _x41
theorem c13882 (_x40 : p true 4 5) (_x22 : ¬ p true 0 1) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 4 6 := fun t => c568 h _x5 _x3 h0 t h1 _x10
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c360 h _x5 _x3 t _x15 h1 _x10
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c352 h _x5 _x3 _x8 h1 _x15 t
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 0 4 := fun t => c13881 h t _x40 _x22 h3 h5 h7 h8 _x34 _x32 _x27 _x37 h9
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c600 h _x5 h11 h0 t h1 _x10
  have h13 : ¬ p false 0 2 := fun t => c218 h h11 t _x15 h1 _x8 h0
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h15 : ¬ p false 3 5 := fun t => c13675 h _x21 t h12 _x40 h11 _x10 _x5 _x3 _x1 _x15 _x27 h0 _x8 _x7
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h17 : ¬ p true 3 5 := fun t => c639 h _x27 h16 _x34 _x40 t h14
  exact c17 h h15 h17
theorem c13883 (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c13879 h t _x15 _x37 _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c13873 h t _x15 _x37 _x29 _x7)
  have h7 : ¬ p false 2 4 := fun t => c13875 h t h6 h5 h4 _x15 h3 h2 _x29 h1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p false 2 3 := fun t => c360 h h5 _x3 t _x15 h9 h6
  have h12 : ¬ p false 4 6 := fun t => c568 h h5 _x3 h2 t h9 h6
  have h13 : ¬ p true 0 1 := fun t => c13880 h t _x3 _x21 _x15 _x37 _x29 _x7
  have h14 : ¬ p true 4 5 := fun t => c13882 h t h13 _x3 _x21 h0 h8 h6 h5 h4 _x15 h3 _x37 h10 _x7
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c620 h t h5 h15 h2 h10 h9
  have h17 : ¬ p false 3 6 := fun t => c538 h h5 h0 h9 t h2 h15
  have h18 : ¬ p false 0 2 := fun t => c13662 h t h15 h6 h5 _x3 h0 _x15 h2 h10 _x7
  exact c1583 h h18 _x7 h11 h7 h16 h17 h12 _x21
theorem c13884 (_x22 : p true 0 1) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c383 h _x27 _x22 _x28 _x34 t _x42
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 2 5 := fun t => c806 h _x11 _x8 _x16 h1 t _x15
  have h3 : ¬ p false 3 6 := fun t => c538 h _x5 _x1 _x11 t _x16 h1
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  exact c269 h _x24 _x22 _x28 h4 _x42 h5
theorem c13885 (_x33 : ¬ p true 2 3) (_x3 : ¬ p false 0 3) (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x32 : ¬ p true 1 6) (_x15 : p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 2 4 := fun t => c13875 h t _x10 _x5 _x32 _x15 _x27 _x16 _x29 _x28
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 0 1 := fun t => c13884 h t h5 h4 _x1 h3 _x5 h1 _x15 _x27 _x16 h0 _x28
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : ¬ p false 4 5 := fun t => c860 h h1 _x10 t _x16 h7 _x15
  have h9 : ¬ p false 3 5 := fun t => c298 h _x5 _x1 h1 _x15 h7 t
  have h10 : ¬ p false 0 4 := fun t => c178 h t _x1 h1 _x15 h7 _x16
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h13 : ¬ p true 1 5 := fun t => c127 h h12 h5 h11 t _x28 h3
  have h14 : ¬ p true 4 6 := fun t => c13812 h h11 _x33 h4 h13 t h5 h6 h12 h3 _x32 _x27 _x29
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p false 2 5 := fun t => c808 h _x10 h0 _x16 h15 _x15 t
  have h17 : ¬ p false 0 2 := fun t => c160 h t _x1 h0 _x16 h15 _x15
  exact c13817 h _x21 h17 h16 h15 _x3 h8 h12 h3 _x1 _x10 h1 _x15 _x27 _x16 _x28
theorem c13886 (_x21 : ¬ p false 5 6) (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c13879 h t _x15 _x37 _x29 _x7)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c13873 h t _x15 _x37 _x29 _x7)
  have h7 : ¬ p false 2 4 := fun t => c13875 h t h6 h5 h4 _x15 h3 h2 _x29 h1
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : ¬ p false 0 3 := fun t => c13883 h t _x21 _x15 _x37 _x29 _x7
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 0 1 := fun t => c13884 h t h13 h11 h0 h8 h5 h9 _x15 h3 h2 h10 h1
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c13885 h t h12 _x21 h0 h6 h5 h4 _x15 h3 h2 _x29 h1)
  have h16 : ¬ p true 4 5 := fun t => c671 h h3 h13 h15 h8 t h11
  have h17 : ¬ p true 1 5 := fun t => c355 h h3 h13 h15 h1 t h11
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c806 h h9 h10 h2 h18 t _x15
  have h20 : ¬ p false 0 6 := fun t => c620 h t h5 h18 h2 h10 h9
  have h21 : ¬ p false 2 3 := fun t => c860 h h9 h6 h18 h2 t _x15
  have h22 : ¬ p false 3 6 := fun t => c538 h h5 h0 h9 t h2 h18
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c1563 h _x7 h21 h7 h19 h20 h22 t _x21)
  have h26 : ¬ p true 0 4 := fun t => c705 h t h13 h24 h11 h23 h8
  have h27 : ¬ p false 3 5 := fun t => c542 h h5 h0 h9 h25 h2 t
  have h28 : p true 4 6 := Classical.byContradiction (fun t => c1293 h h14 _x29 h17 h4 h26 _x37 h16 t)
  have h29 : p true 3 5 := Classical.byContradiction (fun t => c17 h h27 t)
  exact c691 h h3 h13 h29 h23 h8 h28
theorem c13887 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c276 h _x5 _x1 _x8 t _x15 _x21
  have h1 : ¬ p false 4 6 := fun t => c504 h _x5 _x1 _x8 _x16 t _x21
  have h2 : ¬ p false 0 4 := fun t => c596 h _x5 t _x16 _x8 _x11 _x21
  have h3 : ¬ p false 2 5 := fun t => c352 h _x5 _x3 _x8 _x11 _x15 t
  have h4 : ¬ p false 4 5 := fun t => c548 h _x3 _x1 _x11 _x21 t _x16
  have h5 : ¬ p false 1 4 := fun t => c564 h _x5 _x3 _x16 t _x11 _x21
  have h6 : ¬ p false 0 2 := fun t => c344 h _x3 t _x15 _x21 _x10 _x8
  exact c1484 h h6 _x7 h0 h3 h2 h5 h4 h1
theorem c13888 (_x14 : p false 2 5) (_x18 : ¬ p false 3 6) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c806 h _x11 _x8 _x16 t _x14 _x15
  have h1 : ¬ p false 3 5 := fun t => c838 h _x11 _x9 _x16 t _x14 _x15
  exact c1618 h _x3 _x12 h1 _x18 _x4 _x13 h0 _x20
theorem c13889 (_x15 : p false 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 1 6 := fun t => c13712 h t _x15 _x37 _x29 _x7
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c13833 h t _x15 _x37 _x29 _x7)
  have h7 : ¬ p true 0 5 := fun t => c13857 h t _x15 _x37 _x29 _x7
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c13873 h t _x15 _x37 _x29 _x7)
  have h9 : ¬ p false 2 4 := fun t => c13875 h t h8 h6 h4 _x15 h0 h1 _x29 h3
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c13879 h t _x15 _x37 _x29 _x7)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c13886 h t _x15 _x37 _x29 _x7)
  have h13 : ¬ p false 0 4 := fun t => c596 h h6 t h1 h2 h5 h12
  have h14 : ¬ p false 4 6 := fun t => c504 h h6 h11 h2 h1 t h12
  have h15 : ¬ p false 2 3 := fun t => c276 h h6 h11 h2 t _x15 h12
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h19 : ¬ p false 0 3 := fun t => c13887 h t h12 h11 h8 h6 h5 _x15 h1 h2 _x7
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c235 h h0 h20 h18 h3 t h17
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h23 : ¬ p false 3 6 := fun t => c516 h h6 h11 h22 h1 t h12
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h23 t)
  have h25 : ¬ p true 0 1 := fun t => c149 h h20 t h3 h10 h17 h24
  have h26 : ¬ p false 2 5 := fun t => c13888 h t h23 h22 h19 h15 h14 h13 h9 h5 _x15 h1 h2
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  have h28 : ¬ p true 4 5 := fun t => c675 h h0 h20 h18 h27 t h17
  have h29 : ¬ p true 5 6 := fun t => c705 h h16 h20 h24 t h27 h10
  have h30 : ¬ p true 3 5 := fun t => c691 h h0 h20 t h27 h10 h17
  exact c1343 h h25 _x29 h21 h4 h7 h30 h28 h29
theorem c13890 (_x38 : p true 3 5) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c381 h _x27 _x26 _x38 t _x28 _x32
  have h1 : ¬ p true 0 3 := fun t => c273 h t _x22 _x28 _x36 _x42 _x38
  exact c12827 h h0 _x26 _x30 _x36 h1 _x41 _x34 _x22 _x25 _x28 _x29
theorem c13891 (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c12827 h _x33 _x26 _x30 _x36 t _x41 _x34 _x22 _x25 _x28 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1640 h _x29 _x33 _x38 t _x25 _x30 _x34 _x41)
  exact c369 h _x26 h0 h1 _x36 _x28 _x31
theorem c13892 (_x40 : p true 4 5) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 2 4 := fun t => c501 h _x27 _x26 _x40 t _x28 _x32
  have h2 : ¬ p true 4 6 := fun t => c391 h _x26 _x22 _x28 _x36 t _x40
  have h3 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 _x28 _x36
  have h4 : ¬ p true 1 4 := fun t => c499 h _x27 _x26 _x40 t _x28 _x36
  have h5 : ¬ p true 0 2 := fun t => c13523 h _x42 _x40 t _x31 _x22 _x32 _x27 _x29 _x28
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h9 : ¬ p true 3 5 := fun t => c13890 h t h4 h3 h2 h1 _x22 _x42 _x32 _x26 _x36 _x27 _x29 _x28
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c102 h h6 h8 t h10 h0 h7
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c13891 h t h9 h4 h3 h2 h1 _x22 _x26 _x31 _x36 _x29 _x28)
  have h14 : ¬ p true 3 6 := fun t => c303 h _x26 _x22 _x32 t h13 h12
  have h15 : ¬ p true 0 3 := fun t => c357 h _x26 t h13 _x28 _x32 _x42
  exact c1650 h h15 _x29 h9 h14 h3 h4 h1 h2
theorem c13893 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t _x35 _x28 _x32
  have h1 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 _x28 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c1638 h _x29 _x33 h0 h1 t _x34 _x40 _x41)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c1637 h _x29 _x33 h0 h1 t _x34 _x40 _x41)
  exact c471 h _x27 h2 h3 _x31 _x35 _x36
theorem c13894 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c1653 h _x24 _x29 _x33 t _x25 _x34 _x40 _x41)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1658 h _x24 _x29 _x33 t _x25 _x34 _x40 _x41)
  exact c271 h _x26 _x22 _x28 _x36 h0 h1
theorem c13895 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c13893 h t _x33 _x34 _x35 _x41 _x40 _x32 _x26 _x31 _x36 _x27 _x29 _x28
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c13894 h t h0 _x33 _x34 _x41 _x40 _x22 _x26 _x36 _x29 _x28)
  have h2 : ¬ p true 1 4 := fun t => c471 h _x27 h1 t _x31 _x35 _x36
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c1657 h h0 _x29 _x33 t h2 _x34 _x40 _x41)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1652 h h0 _x29 _x33 t h2 _x34 _x40 _x41)
  exact c271 h _x26 _x22 _x28 _x36 h4 h3
theorem c13896 (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c13892 h t _x22 _x42 _x32 _x26 _x31 _x36 _x27 _x29 _x28
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c13895 h t _x34 _x35 _x41 h0 _x22 _x32 _x26 _x31 _x36 _x27 _x29 _x28)
  have h2 : ¬ p true 3 6 := fun t => c303 h _x26 _x22 _x32 t h1 _x35
  have h3 : ¬ p true 0 3 := fun t => c357 h _x26 t h1 _x28 _x32 _x42
  have h4 : ¬ p true 3 5 := fun t => c381 h _x27 _x26 t h1 _x28 _x32
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c1648 h h3 _x29 h4 h2 t _x34 h0 _x41)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c1647 h h3 _x29 h4 h2 t _x34 h0 _x41)
  exact c471 h _x27 h5 h6 _x31 _x35 _x36
theorem c13897 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c365 h _x27 _x24 t _x35 _x28 _x32
  have h1 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 _x28 _x31
  exact c1639 h _x29 _x33 h0 h1 _x25 _x30 _x40 _x41
theorem c13898 (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c13897 h t _x33 _x30 _x25 _x35 _x41 _x40 _x32 _x26 _x31 _x36 _x27 _x29 _x28
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1659 h h0 _x29 _x33 t _x25 _x30 _x40 _x41)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c1654 h h0 _x29 _x33 t _x25 _x30 _x40 _x41)
  exact c271 h _x26 _x22 _x28 _x36 h2 h1
theorem c13899 (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c13892 h t _x22 _x42 _x32 _x26 _x31 _x36 _x27 _x29 _x28
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13896 h t _x35 _x41 _x22 _x42 _x32 _x26 _x31 _x36 _x27 _x29 _x28)
  have h2 : ¬ p true 0 4 := fun t => c479 h _x27 t h1 _x35 _x31 _x32
  have h3 : ¬ p true 1 4 := fun t => c497 h _x27 _x26 _x35 h1 t _x32
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c13898 h t h3 h2 _x35 _x41 h0 _x22 _x32 _x26 _x31 _x36 _x27 _x29 _x28)
  have h5 : ¬ p true 3 6 := fun t => c303 h _x26 _x22 _x32 t h4 _x35
  have h6 : ¬ p true 0 3 := fun t => c357 h _x26 t h4 _x28 _x32 _x42
  have h7 : ¬ p true 3 5 := fun t => c381 h _x27 _x26 t h4 _x28 _x32
  exact c1649 h h6 _x29 h7 h5 h2 h3 h0 _x41
theorem c13900 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h1 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 _x28 _x31
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c1638 h _x29 _x33 h0 h1 t _x34 _x40 _x41)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c1637 h _x29 _x33 h0 h1 t _x34 _x40 _x41)
  exact c469 h _x26 h2 h3 _x28 _x36 _x42
theorem c13901 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 5 := fun t => c13899 h t _x41 _x22 _x42 _x32 _x26 _x31 _x36 _x27 _x29 _x28
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c13892 h t _x22 _x42 _x32 _x26 _x31 _x36 _x27 _x29 _x28
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 0 3 := fun t => c13900 h t _x33 _x34 _x41 h2 _x42 _x26 _x31 _x36 _x27 _x29 _x28
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c13894 h t h5 _x33 _x34 _x41 h2 _x22 _x26 _x36 _x29 _x28)
  have h7 : ¬ p true 1 4 := fun t => c469 h _x26 h6 t _x28 _x36 _x42
  have h8 : ¬ p true 0 2 := fun t => c13000 h _x26 h7 _x31 _x33 _x32 _x36 h6 t _x28 _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  exact c104 h _x3 h10 h1 h3 h9 h4
theorem c13902 (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c13892 h t _x22 _x42 _x32 _x26 _x31 _x36 _x27 _x29 _x28
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c13901 h t _x34 _x41 _x22 _x3 _x42 _x32 _x26 _x31 _x36 _x27 _x29 _x28)
  have h2 : ¬ p true 0 3 := fun t => c357 h _x26 t h1 _x28 _x32 _x42
  have h3 : ¬ p true 3 5 := fun t => c381 h _x27 _x26 t h1 _x28 _x32
  have h4 : ¬ p true 3 6 := fun t => c371 h _x27 _x26 _x31 _x28 h1 t
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c1648 h h2 _x29 h3 h4 t _x34 h0 _x41)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c1647 h h2 _x29 h3 h4 t _x34 h0 _x41)
  exact c469 h _x26 h5 h6 _x28 _x36 _x42
theorem c13903 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h1 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 _x28 _x31
  exact c1639 h _x29 _x33 h0 h1 _x25 _x30 _x40 _x41
theorem c13904 (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c13903 h t _x33 _x30 _x25 _x41 _x40 _x26 _x31 _x36 _x27 _x29 _x28
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1654 h h0 _x29 _x33 t _x25 _x30 _x40 _x41)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1659 h h0 _x29 _x33 t _x25 _x30 _x40 _x41)
  exact c271 h _x26 _x22 _x28 _x36 h1 h2
theorem c13905 (_x41 : ¬ p true 4 6) (_x22 : p true 0 1) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c13892 h t _x22 _x42 _x32 _x26 _x31 _x36 _x27 _x29 _x28
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13902 h t _x41 _x22 _x3 _x42 _x32 _x26 _x31 _x36 _x27 _x29 _x28)
  have h2 : ¬ p true 0 4 := fun t => c477 h _x26 t h1 _x28 _x32 _x42
  have h3 : ¬ p true 1 4 := fun t => c493 h _x27 _x26 _x31 t h1 _x36
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c13904 h t h3 h2 _x41 h0 _x22 _x26 _x31 _x36 _x27 _x29 _x28)
  have h5 : ¬ p true 0 3 := fun t => c357 h _x26 t h4 _x28 _x32 _x42
  have h6 : ¬ p true 3 5 := fun t => c381 h _x27 _x26 t h4 _x28 _x32
  have h7 : ¬ p true 3 6 := fun t => c371 h _x27 _x26 _x31 _x28 h4 t
  exact c1649 h h5 _x29 h6 h7 h2 h3 h0 _x41
theorem c13906 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x13 : p false 2 4) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 0 4 := fun t => c489 h h2 t _x41 h4 h1 h0
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : ¬ p true 2 4 := fun t => c491 h h6 h2 h0 h1 t _x41
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 3 5 := fun t => c363 h h6 _x24 t h0 h1 h4
  have h13 : ¬ p true 3 6 := fun t => c369 h h2 _x24 t h4 h1 h0
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1641 h _x29 _x33 h12 h13 h5 t h7 _x40)
  have h16 : ¬ p true 0 2 := fun t => c13558 h h7 h5 h12 h13 _x33 _x40 h9 h2 t _x29 h1
  have h17 : ¬ p true 2 5 := fun t => c495 h h6 h2 t h1 h15 _x41
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : ¬ p false 0 6 := fun t => c13461 h h14 _x13 _x21 _x5 h8 t h18 _x1 h10 h11 _x7
  have h21 : ¬ p false 1 4 := fun t => c104 h _x3 h18 h19 h8 t h11
  have h22 : ¬ p false 4 6 := fun t => c652 h _x3 h18 h19 h8 t h14
  exact c1374 h _x1 _x7 h21 _x10 h20 h3 h22 _x21
theorem c13907 (_x30 : ¬ p true 1 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c1656 h _x24 _x29 _x33 t _x25 _x30 _x34 _x40)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1661 h _x24 _x29 _x33 t _x25 _x30 _x34 _x40)
  exact c271 h _x26 _x22 _x28 _x36 h0 h1
theorem c13908 (_x33 : ¬ p true 2 3) (_x13 : p false 2 4) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 0 4 := fun t => c489 h h2 t _x41 h4 h1 h0
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : ¬ p true 2 4 := fun t => c491 h h7 h2 h0 h1 t _x41
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h15 : ¬ p true 0 3 := fun t => c13906 h t _x33 _x13 _x41 _x40 _x1 _x3 _x21 _x5 _x10 _x37 _x29 _x7
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c13907 h t h15 _x33 h5 h8 _x40 h10 h2 h4 _x29 h1)
  have h17 : ¬ p true 2 5 := fun t => c495 h h7 h2 t h1 h16 _x41
  have h18 : ¬ p true 0 2 := fun t => c433 h h2 t h1 h16 _x41 h11
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h21 : ¬ p false 1 4 := fun t => c104 h _x3 h20 h19 h9 t h13
  have h22 : ¬ p false 0 6 := fun t => c13198 h h14 _x1 _x3 t h9 h19 h21 _x10 h6 h12 _x7
  have h23 : p false 4 6 := Classical.byContradiction (fun t => c1374 h _x1 _x7 h21 _x10 h22 h3 t _x21)
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c8332 h _x7 h21 h22 h3 _x21 h14 _x1 t h9 h20 h6)
  exact c652 h _x3 h20 h19 h9 h23 h24
theorem c13909 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c13905 h t h7 _x3 h6 _x32 h2 h0 h4 h5 _x29 h1)
  have h9 : ¬ p true 0 4 := fun t => c489 h h2 t h8 h4 h1 h0
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p true 2 4 := fun t => c491 h h5 h2 h0 h1 t h8
  have h12 : ¬ p true 4 5 := fun t => c13892 h t h7 h6 _x32 h2 h0 h4 h5 _x29 h1
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c13908 h t _x13 h8 h12 _x1 _x3 _x21 _x5 _x10 _x37 _x29 _x7)
  have h16 : ¬ p true 0 3 := fun t => c357 h h2 t h15 h1 _x32 h6
  have h17 : ¬ p true 3 5 := fun t => c381 h h5 h2 t h15 h1 _x32
  have h18 : ¬ p true 2 5 := fun t => c12115 h h2 h12 _x32 h4 t h15 h0 h7 h8 _x29
  have h19 : ¬ p true 3 6 := fun t => c371 h h5 h2 h0 h1 h15 t
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h23 : p true 1 4 := Classical.byContradiction (fun t => c1651 h h16 _x29 h17 h19 h9 t h11 h12)
  have h24 : ¬ p false 0 6 := fun t => c710 h t h10 _x13 h21 h20 h22
  have h25 : ¬ p true 0 2 := fun t => c433 h h2 t h1 h23 h8 h6
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h25)
  have h27 : ¬ p false 1 4 := fun t => c104 h _x3 h26 h21 h13 t h14
  have h28 : ¬ p false 4 6 := fun t => c652 h _x3 h26 h21 h13 t h22
  exact c1374 h _x1 _x7 h27 _x10 h24 h3 h28 _x21
theorem c13910 (_x1 : ¬ p false 0 1) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c13905 h t h7 _x3 h0 _x32 h1 h2 h4 h5 _x29 h6)
  have h9 : ¬ p true 2 4 := fun t => c491 h h5 h1 h2 h6 t h8
  have h10 : ¬ p false 2 4 := fun t => c13909 h t _x1 _x3 _x21 _x32 _x5 _x10 _x37 _x29 _x7
  exact c13 h h10 h9
theorem c13911 (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x40 : ¬ p true 4 5) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c13907 h _x30 t _x33 _x25 _x34 _x40 _x22 _x26 _x36 _x29 _x28)
  have h1 : ¬ p true 3 5 := fun t => c363 h _x27 h0 t _x31 _x28 _x36
  have h2 : ¬ p true 3 6 := fun t => c369 h _x26 h0 t _x36 _x28 _x31
  exact c13558 h _x34 _x25 h1 h2 _x33 _x40 _x42 _x26 _x23 _x29 _x28
theorem c13913 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c499 h _x27 _x26 _x40 t _x28 _x36
  have h1 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 _x28 _x36
  have h2 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h3 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 _x28 _x31
  exact c1640 h _x29 _x33 h2 h3 h1 h0 _x34 _x41
theorem c13914 (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c499 h _x27 _x26 _x40 t _x28 _x36
  have h1 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 _x28 _x36
  have h2 : ¬ p true 0 3 := fun t => c13913 h t _x33 _x40 _x34 _x41 _x26 _x31 _x36 _x27 _x29 _x28
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c1660 h h2 _x29 _x33 t h1 h0 _x34 _x41)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1655 h h2 _x29 _x33 t h1 h0 _x34 _x41)
  exact c319 h _x26 _x23 _x28 _x32 h4 h3
theorem c13915 (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 _x28 _x36
  have h1 : ¬ p true 1 4 := fun t => c499 h _x27 _x26 _x40 t _x28 _x36
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : ¬ p false 0 2 := fun t => c4881 h h2 _x3 _x1 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c13914 h t h4 _x40 _x34 _x41 _x32 _x26 _x31 _x36 _x27 _x29 _x28)
  have h6 : ¬ p true 0 3 := fun t => c357 h _x26 t h5 _x28 _x32 _x42
  have h7 : ¬ p true 3 5 := fun t => c381 h _x27 _x26 t h5 _x28 _x32
  have h8 : ¬ p true 3 6 := fun t => c371 h _x27 _x26 _x31 _x28 h5 t
  exact c1650 h h6 _x29 h7 h8 h0 h1 _x34 _x41
theorem c13916 (_x25 : ¬ p true 0 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1653 h _x24 _x29 _x33 t _x25 _x34 _x40 _x41)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1658 h _x24 _x29 _x33 t _x25 _x34 _x40 _x41)
  have h3 : ¬ p false 0 2 := fun t => c4881 h h0 _x3 _x1 t
  have h4 : ¬ p true 0 2 := fun t => c319 h _x26 t _x28 _x32 h1 h2
  exact c2 h h3 h4
theorem c13917 (_x33 : ¬ p true 2 3) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 4 5 := fun t => c13915 h t _x34 _x41 _x1 _x3 _x42 _x32 _x26 _x31 h0 _x27 _x29 _x28
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h7 : ¬ p true 0 3 := fun t => c13900 h t _x33 _x34 _x41 h1 _x42 _x26 _x31 h0 _x27 _x29 _x28
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c13916 h t h7 _x33 h1 _x34 _x41 _x1 _x3 _x32 _x26 _x29 _x28)
  have h9 : ¬ p true 1 4 := fun t => c469 h _x26 h8 t _x28 h0 _x42
  have h10 : ¬ p true 0 2 := fun t => c13000 h _x26 h9 _x31 _x33 _x32 h0 h8 t _x28 _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : ¬ p false 2 5 := fun t => c54 h _x3 _x1 h11 h2 t h6
  exact c2437 h h12 _x1 h4 h5 h3 h6 h13 _x15
theorem c13918 (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 4 5 := fun t => c13915 h t _x34 _x41 _x1 _x3 _x42 _x32 _x26 _x31 h0 _x27 _x29 _x28
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c13917 h t _x34 _x41 _x1 _x3 _x42 _x32 _x26 _x31 _x15 _x27 _x29 _x28)
  have h3 : ¬ p true 0 3 := fun t => c357 h _x26 t h2 _x28 _x32 _x42
  have h4 : ¬ p true 3 5 := fun t => c381 h _x27 _x26 t h2 _x28 _x32
  have h5 : ¬ p true 3 6 := fun t => c371 h _x27 _x26 _x31 _x28 h2 t
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c1648 h h3 _x29 h4 h5 t _x34 h1 _x41)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c1647 h h3 _x29 h4 h5 t _x34 h1 _x41)
  exact c469 h _x26 h6 h7 _x28 h0 _x42
theorem c13919 (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c13903 h t _x33 _x30 _x25 _x41 _x40 _x26 _x31 _x36 _x27 _x29 _x28
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1654 h h0 _x29 _x33 t _x25 _x30 _x40 _x41)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c1659 h h0 _x29 _x33 t _x25 _x30 _x40 _x41)
  exact c315 h _x27 _x23 _x28 _x31 h2 h1
theorem c13920 (_x41 : ¬ p true 4 6) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13918 h t _x41 _x1 _x3 _x42 _x32 _x26 _x31 _x15 _x27 _x29 _x28)
  have h2 : ¬ p true 4 5 := fun t => c501 h _x27 _x26 t h1 _x28 _x32
  have h3 : ¬ p true 0 4 := fun t => c477 h _x26 t h1 _x28 _x32 _x42
  have h4 : ¬ p true 1 4 := fun t => c493 h _x27 _x26 _x31 t h1 h0
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h6 : ¬ p false 0 2 := fun t => c4881 h h5 _x3 _x1 t
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c13919 h t h7 h4 h3 h2 _x41 _x26 _x31 h0 _x27 _x29 _x28)
  have h9 : ¬ p true 0 3 := fun t => c357 h _x26 t h8 _x28 _x32 _x42
  have h10 : ¬ p true 3 5 := fun t => c381 h _x27 _x26 t h8 _x28 _x32
  have h11 : ¬ p true 3 6 := fun t => c371 h _x27 _x26 _x31 _x28 h8 t
  exact c1649 h h9 _x29 h10 h11 h3 h4 h2 _x41
theorem c13921 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h1 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 _x28 _x31
  exact c13558 h _x34 _x25 h0 h1 _x33 _x40 _x42 _x26 _x23 _x29 _x28
theorem c13922 (_x33 : ¬ p true 2 3) (_x23 : p true 0 2) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c433 h _x26 _x23 _x28 t _x41 _x42
  have h1 : ¬ p true 4 5 := fun t => c439 h _x26 _x23 _x28 _x32 _x41 t
  have h2 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 _x36 _x28 _x31
  have h3 : ¬ p true 2 4 := fun t => c491 h _x27 _x26 _x31 _x28 t _x41
  have h4 : ¬ p true 0 3 := fun t => c13921 h t _x33 h1 _x23 h2 h3 _x42 _x26 _x31 _x36 _x27 _x29 _x28
  have h5 : ¬ p true 3 6 := fun t => c12455 h _x32 h0 h4 _x26 t h2 _x23 _x31 _x41 _x28 _x29
  exact c1656 h h4 _x29 _x33 h5 h2 h0 h3 h1
theorem c13923 (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x32 : p true 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c13910 h t _x3 _x21 _x32 _x5 _x10 _x37 _x29 _x7)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c13920 h t h7 _x3 h0 _x32 h1 h2 h3 h5 _x29 h6)
  have h9 : ¬ p true 2 4 := fun t => c491 h h5 h1 h2 h6 t h8
  have h10 : ¬ p true 0 4 := fun t => c489 h h1 t h8 h4 h6 h2
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c4881 h h11 _x3 h7 t
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c439 h h1 h13 h6 _x32 h8 t
  have h15 : ¬ p true 1 4 := fun t => c433 h h1 h13 h6 t h8 h0
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c13922 h t h13 h8 h0 _x32 h1 h2 h4 h5 _x29 h6)
  have h17 : ¬ p true 0 3 := fun t => c357 h h1 t h16 h6 _x32 h0
  have h18 : ¬ p true 3 5 := fun t => c381 h h5 h1 t h16 h6 _x32
  have h19 : ¬ p true 3 6 := fun t => c371 h h5 h1 h2 h6 h16 t
  exact c1651 h h17 _x29 h18 h19 h10 h15 h9 h14
theorem c13924 (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t _x28 _x31 _x42
  have h1 : ¬ p true 4 5 := fun t => c13913 h _x24 h0 t _x34 _x41 _x26 _x31 _x36 _x27 _x29 _x28
  exact c13900 h _x24 h0 _x34 _x41 h1 _x42 _x26 _x31 _x36 _x27 _x29 _x28
theorem c13925 (_x41 : ¬ p true 4 6) (_x24 : p true 0 3) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c355 h _x27 _x24 t _x28 _x31 _x42
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c13924 h t _x41 _x24 _x42 _x26 _x31 _x36 _x27 _x29 _x28)
  have h2 : ¬ p true 4 5 := fun t => c501 h _x27 _x26 t h1 _x28 _x32
  have h3 : ¬ p true 0 4 := fun t => c477 h _x26 t h1 _x28 _x32 _x42
  have h4 : ¬ p true 1 4 := fun t => c493 h _x27 _x26 _x31 t h1 _x36
  exact c13903 h _x24 h0 h4 h3 _x41 h2 _x26 _x31 _x36 _x27 _x29 _x28
theorem c13926 (_x40 : p true 4 5) (_x2 : p false 0 2) (_x41 : p true 4 6) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 4 := fun t => c489 h h1 t _x41 h2 _x28 h0
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : ¬ p true 2 4 := fun t => c491 h _x27 h1 h0 _x28 t _x41
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p true 0 1 := fun t => c391 h h1 t _x28 h2 _x41 _x40
  have h8 : ¬ p true 1 4 := fun t => c499 h _x27 h1 _x40 t _x28 h2
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h11 : ¬ p false 4 5 := fun t => c56 h _x2 h9 h10 t _x17 _x12
  have h12 : ¬ p false 4 6 := fun t => c164 h _x2 h9 _x8 _x18 t h6
  have h13 : ¬ p false 2 5 := fun t => c42 h h4 h9 _x8 _x17 t h6
  have h14 : ¬ p false 0 6 := fun t => c166 h t h9 h10 h6 _x12 _x18
  exact c1880 h _x5 _x10 h13 h11 h14 _x11 _x15 h12
theorem c13927 (_x21 : ¬ p false 5 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h9 : ¬ p false 0 3 := fun t => c13923 h t _x21 h0 _x5 _x10 _x37 _x29 _x7
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 3 5 := fun t => c363 h h5 h10 t h2 h7 h4
  have h12 : ¬ p true 2 3 := fun t => c355 h h5 h10 t h7 h2 h8
  have h13 : ¬ p true 3 6 := fun t => c369 h h1 h10 t h4 h7 h2
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c13925 h t h10 h8 h0 h1 h2 h4 h5 _x29 h7)
  have h18 : ¬ p true 2 4 := fun t => c491 h h5 h1 h2 h7 t h17
  have h19 : ¬ p true 0 4 := fun t => c489 h h1 t h17 h4 h7 h2
  have h20 : ¬ p true 0 2 := fun t => c13922 h h12 t h17 h8 h0 h1 h2 h4 h5 _x29 h7
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h20)
  have h24 : ¬ p true 4 5 := fun t => c13926 h t h23 h17 h16 h15 h14 _x11 _x5 _x10 h3 h5 h6 h7
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h24)
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c1641 h _x29 h12 h11 h13 h19 t h18 h24)
  have h27 : ¬ p false 0 6 := fun t => c638 h t h23 h21 h25 h14 h16
  have h28 : ¬ p false 0 1 := fun t => c44 h h23 t h6 h14 h25 h21
  have h29 : ¬ p true 2 5 := fun t => c495 h h5 h1 t h7 h26 h17
  have h30 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h29)
  have h31 : ¬ p false 1 4 := fun t => c102 h h22 h23 h30 h14 h6 t
  have h32 : ¬ p false 4 6 := fun t => c648 h h22 h23 h30 h14 h16 t
  exact c1374 h h28 _x7 h31 _x10 h27 h3 h32 _x21
theorem c13928 (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 _x28 _x36
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 1 4 := fun t => c499 h _x27 _x26 _x40 t _x28 _x36
  have h3 : ¬ p true 2 4 := fun t => c501 h _x27 _x26 _x40 t _x28 _x32
  have h4 : ¬ p true 0 2 := fun t => c13914 h _x33 t _x40 h3 _x41 _x32 _x26 _x31 _x36 _x27 _x29 _x28
  have h5 : ¬ p true 0 3 := fun t => c13913 h t _x33 _x40 h3 _x41 _x26 _x31 _x36 _x27 _x29 _x28
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h8 : ¬ p true 0 1 := fun t => c12827 h _x33 _x26 h2 _x36 h5 _x41 h3 t h0 _x28 _x29
  have h9 : ¬ p false 0 1 := fun t => c4881 h h1 h7 t h6
  exact c1 h h9 h8
theorem c13929 (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c501 h _x27 _x26 _x40 t _x28 _x32
  have h1 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 _x28 _x36
  have h2 : ¬ p true 1 4 := fun t => c499 h _x27 _x26 _x40 t _x28 _x36
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c13928 h t _x40 _x41 _x32 _x26 _x31 _x36 _x27 _x29 _x28)
  have h4 : ¬ p true 0 3 := fun t => c361 h _x26 t h3 _x36 _x32 _x31
  have h5 : ¬ p true 3 5 := fun t => c381 h _x27 _x26 t h3 _x28 _x32
  have h6 : ¬ p true 3 6 := fun t => c371 h _x27 _x26 _x31 _x28 h3 t
  exact c1650 h h4 _x29 h5 h6 h1 h2 h0 _x41
theorem c13930 (_x3 : p false 0 3) (_x14 : p false 2 5) (_x13 : p false 2 4) (_x18 : p false 3 6) (_x12 : p false 2 3) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 2 := fun t => c652 h _x3 t _x14 _x19 _x20 _x18
  have h1 : ¬ p false 0 4 := fun t => c704 h t _x3 _x18 _x21 _x14 _x13
  have h2 : ¬ p false 0 6 := fun t => c670 h t _x3 _x12 _x13 _x19 _x21
  exact c9503 h _x21 _x5 _x20 _x13 _x11 _x12 h2 h1 _x18 _x7 h0 _x14
theorem c13931 (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x9 : ¬ p false 1 4) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c654 h t _x2 _x14 _x21 _x18 _x16
  have h1 : ¬ p false 0 6 := fun t => c646 h t _x2 _x14 _x17 _x16 _x20
  exact c863 h _x3 h0 _x5 h1 _x7 _x9 _x10 _x11
theorem c13932 (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c369 h h0 _x24 t h4 h2 h1
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : ¬ p true 3 5 := fun t => c363 h h7 _x24 t h1 h2 h4
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h12 : ¬ p true 4 5 := fun t => c13929 h t _x41 h11 h0 h1 h4 h7 _x29 h2
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c13927 h t _x11 _x5 _x10 _x37 _x29 _x7)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c1638 h _x29 _x33 h8 h5 t _x34 h12 _x41)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1637 h _x29 _x33 h8 h5 t _x34 h12 _x41)
  have h21 : ¬ p true 2 5 := fun t => c13893 h _x24 _x33 _x34 t _x41 h12 h11 h0 h1 h4 h7 _x29 h2
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h23 : ¬ p false 1 4 := fun t => c796 h t h17 h10 h22 h15 h14
  have h24 : ¬ p false 0 3 := fun t => c13930 h t h22 h18 h6 h10 h13 h14 h15 _x11 _x5 _x7
  have h25 : ¬ p false 0 2 := fun t => c13931 h t h24 h23 h22 h6 h9 h14 h15 _x11 _x5 _x10 h16 _x7
  have h26 : p false 0 6 := Classical.byContradiction (fun t => c873 h h25 h24 _x5 t _x7 h23 _x10 _x11)
  exact c12994 h _x5 h20 _x10 h10 h11 h4 h19 h13 h25 h16 h14 _x7 h17 h26
theorem c13933 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p true 4 5 := fun t => c13929 h t _x41 h6 h5 h4 h3 h1 _x29 h0
  have h8 : ¬ p true 3 5 := fun t => c363 h h1 _x24 t h4 h0 h3
  have h9 : ¬ p true 3 6 := fun t => c369 h h5 _x24 t h3 h0 h4
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13932 h t _x24 _x33 _x41 _x11 _x5 _x10 _x37 _x29 _x7)
  have h11 : ¬ p true 0 4 := fun t => c481 h h5 t h10 h3 h6 h4
  have h12 : ¬ p true 1 4 := fun t => c493 h h1 h5 h4 t h10 h3
  exact c1639 h _x29 _x33 h8 h9 h11 h12 h7 _x41
theorem c13934 (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : ¬ p true 0 1 := fun t => c13894 h _x25 _x24 _x33 _x34 _x41 _x40 t _x26 _x36 _x29 _x28
  have h2 : ¬ p false 0 1 := fun t => c13916 h _x25 _x24 _x33 _x40 _x34 _x41 t h0 _x32 _x26 _x29 _x28
  exact c1 h h2 h1
theorem c13935 (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 6 := fun t => c670 h t h1 h0 h3 h2 _x21
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h10 : ¬ p true 0 2 := fun t => c12999 h _x34 _x41 _x29 h7 _x30 _x40 h8 _x33 h6 _x36 t _x28
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c1657 h _x24 _x29 _x33 t _x30 _x34 _x40 _x41)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h13 : ¬ p true 0 1 := fun t => c271 h h7 t _x28 _x36 _x39 h11
  have h14 : ¬ p false 0 1 := fun t => c13191 h h4 h0 _x21 _x11 h2 _x5 _x10 t h5 h9 h12
  exact c1 h h14 h13
theorem c13936 (_x14 : p false 2 5) (_x6 : ¬ p false 0 6) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 1 4 := fun t => c796 h t _x8 _x12 _x14 _x21 _x20
  have h1 : ¬ p false 0 4 := fun t => c676 h t _x3 _x12 _x14 _x21 _x20
  have h2 : ¬ p false 0 2 := fun t => c656 h _x3 t _x14 _x21 _x20 _x16
  exact c868 h h2 h1 _x5 _x6 _x7 h0 _x10 _x11
theorem c13937 (_x34 : ¬ p true 2 4) (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c13933 h t _x33 _x41 _x11 _x5 _x10 _x37 _x29 _x7
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h0)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h10 : ¬ p true 4 5 := fun t => c13929 h t _x41 h9 h8 h7 h6 h4 _x29 h3
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c13927 h t _x11 _x5 _x10 _x37 _x29 _x7)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h17 : ¬ p false 0 6 := fun t => c670 h t h1 h2 h16 h11 h13
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c13934 h t _x34 h0 _x33 h10 _x41 h9 h8 h6 _x29 h3)
  have h19 : ¬ p false 2 5 := fun t => c13936 h t h17 h1 h2 h12 h13 _x11 _x5 _x10 h14 h15 _x7
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c471 h h4 h18 t h7 h20 h6
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c1652 h h0 _x29 _x33 t h21 _x34 h10 _x41)
  exact c13935 h h21 h22 _x34 h0 _x33 h10 _x41 h13 _x11 _x5 _x10 h6 _x29 h3
theorem c13938 (_x33 : ¬ p true 2 3) (_x41 : ¬ p true 4 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p true 4 5 := fun t => c13929 h t _x41 h6 h5 h4 h3 h1 _x29 h0
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c13927 h t _x11 _x5 _x10 _x37 _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h13 : ¬ p true 0 3 := fun t => c13933 h t _x33 _x41 _x11 _x5 _x10 _x37 _x29 _x7
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13937 h t _x33 _x41 _x11 _x5 _x10 _x37 _x29 _x7)
  have h16 : ¬ p true 0 4 := fun t => c481 h h5 t h15 h3 h6 h4
  have h17 : ¬ p true 1 4 := fun t => c493 h h1 h5 h4 t h15 h3
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p true 0 2 := fun t => c13919 h _x33 t h17 h16 h7 _x41 h5 h4 h3 h1 _x29 h0
  have h20 : ¬ p true 0 1 := fun t => c13904 h _x33 h17 h16 _x41 h7 t h5 h4 h3 h1 _x29 h0
  have h21 : ¬ p false 0 6 := fun t => c550 h t h14 h11 h18 h8 h10
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h23 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  exact c13191 h h21 h12 h10 _x11 h8 _x5 _x10 h23 h9 h18 h22
theorem c13939 (_x34 : ¬ p true 2 4) (_x39 : ¬ p true 3 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x21 : p false 5 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c1648 h _x24 _x29 _x38 _x39 t _x34 _x40 _x41)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c1647 h _x24 _x29 _x38 _x39 t _x34 _x40 _x41)
  have h11 : ¬ p false 0 2 := fun t => c644 h h2 t h8 h3 _x21 h1
  have h12 : ¬ p true 2 5 := fun t => c473 h h5 h9 h10 h4 _x36 t
  have h13 : ¬ p false 0 6 := fun t => c13006 h h5 h1 h2 h10 h6 h4 _x36 h9 h3 t
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h12)
  have h15 : ¬ p false 1 4 := fun t => c824 h t h7 h0 _x21 h14 h8
  have h16 : ¬ p false 0 4 := fun t => c704 h t h2 h0 _x21 h14 h8
  exact c868 h h11 h16 _x5 h13 _x7 h15 _x10 _x11
theorem c13940 (_x41 : ¬ p true 4 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c13927 h t _x11 _x5 _x10 _x37 _x29 _x7)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 4 5 := fun t => c13929 h t _x41 h1 h2 h3 h5 h6 _x29 h7
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c13938 h t _x41 _x11 _x5 _x10 _x37 _x29 _x7)
  have h10 : ¬ p true 0 3 := fun t => c361 h h2 t h9 h5 h1 h3
  have h11 : ¬ p true 3 5 := fun t => c381 h h6 h2 t h9 h7 h1
  have h12 : ¬ p true 3 6 := fun t => c371 h h6 h2 h3 h7 h9 t
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13939 h t h12 h11 h10 h8 _x41 h0 _x11 _x5 _x10 h5 _x29 _x7)
  have h14 : ¬ p true 0 4 := fun t => c481 h h2 t h13 h5 h1 h3
  have h15 : ¬ p true 1 4 := fun t => c493 h h6 h2 h3 t h13 h5
  exact c1649 h h10 _x29 h11 h12 h14 h15 h8 _x41
theorem c13941 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p true 0 4 := fun t => c489 h h1 t _x41 h2 _x28 h0
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : ¬ p true 0 1 := fun t => c391 h h1 t _x28 h2 _x41 _x40
  have h7 : ¬ p true 0 2 := fun t => c435 h _x27 t _x28 h0 _x40 _x41
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h10 : ¬ p false 0 3 := fun t => c4881 h h4 t h8 h9
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c363 h _x27 h11 t h0 _x28 h2
  have h13 : ¬ p true 3 6 := fun t => c369 h h1 h11 t h2 _x28 h0
  have h14 : ¬ p true 2 3 := fun t => c361 h h1 h11 t h2 h5 h0
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  exact c13926 h _x40 h9 _x41 h16 h17 h15 _x11 _x5 _x10 _x15 _x27 _x8 _x28
theorem c13942 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 _x36 _x28 _x31
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : ¬ p true 2 4 := fun t => c491 h _x27 _x26 _x31 _x28 t _x41
  have h5 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h6 : ¬ p true 3 6 := fun t => c369 h _x26 _x24 t _x36 _x28 _x31
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c1641 h _x29 _x33 h5 h6 h2 t h4 _x40)
  have h9 : ¬ p false 0 2 := fun t => c632 h h3 t h0 h7 _x21 h1
  have h10 : ¬ p true 0 2 := fun t => c463 h _x26 t _x36 _x41 h8 _x31
  exact c2 h h9 h10
theorem c13943 (_x30 : ¬ p true 1 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : ¬ p true 0 1 := fun t => c13907 h _x30 _x24 _x33 _x25 _x34 _x40 t _x26 _x36 _x29 _x28
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c1661 h _x24 _x29 _x33 t _x25 _x30 _x34 _x40)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c1656 h _x24 _x29 _x33 t _x25 _x30 _x34 _x40)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h6 : ¬ p true 0 2 := fun t => c319 h _x26 t _x28 _x32 h4 h3
  have h7 : ¬ p false 0 2 := fun t => c4881 h h1 h0 h5 t
  exact c2 h h7 h6
theorem c13944 (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 h4 h2 h1
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : ¬ p true 2 4 := fun t => c491 h h7 _x26 h1 h2 t _x41
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p true 0 3 := fun t => c13942 h t _x33 _x40 _x41 _x21 _x26 h1 h4 h7 _x29 h2
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c670 h t h13 h11 h9 h0 _x21
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c13943 h t h12 _x33 _x40 h5 h8 _x32 _x26 h4 _x29 h2)
  have h16 : ¬ p true 2 5 := fun t => c495 h h7 _x26 t h2 h15 _x41
  have h17 : ¬ p true 0 2 := fun t => c463 h _x26 t h4 _x41 h15 h1
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : ¬ p false 3 6 := fun t => c704 h h6 h13 t _x21 h18 h9
  have h21 : ¬ p false 4 6 := fun t => c676 h h6 h13 h11 h18 _x21 t
  have h22 : ¬ p false 0 1 := fun t => c36 h h6 t h10 h11 h18 h0
  have h23 : ¬ p false 1 4 := fun t => c104 h h13 h19 h18 h0 t h10
  exact c1376 h h22 _x7 h23 _x10 h14 h3 h20 h21
theorem c13945 (_x11 : ¬ p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c13927 h t _x11 _x5 _x10 _x37 _x29 _x7)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c13940 h t _x11 _x5 _x10 _x37 _x29 _x7)
  have h10 : ¬ p true 2 4 := fun t => c491 h h4 h0 h1 h6 t h9
  have h11 : ¬ p true 0 4 := fun t => c489 h h0 t h9 h3 h6 h1
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : ¬ p true 4 5 := fun t => c13941 h t h9 _x11 _x5 _x10 h2 h4 h5 h6
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c13944 h t h14 h9 h8 h7 h0 _x10 _x37 _x29 _x7)
  have h16 : ¬ p true 0 3 := fun t => c361 h h0 t h15 h3 h7 h1
  have h17 : ¬ p true 3 5 := fun t => c381 h h4 h0 t h15 h6 h7
  have h18 : ¬ p true 3 6 := fun t => c371 h h4 h0 h1 h6 h15 t
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c1651 h h16 _x29 h17 h18 h11 t h10 h14)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h22 : ¬ p true 2 5 := fun t => c495 h h4 h0 t h6 h20 h9
  have h23 : ¬ p false 2 5 := fun t => c704 h h13 h19 h21 h8 t h12
  exact c14 h h23 h22
theorem c13946 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h8 : ¬ p true 0 4 := fun t => c483 h h7 t _x40 h3 h6 h5
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h11 : ¬ p false 0 2 := fun t => c204 h h9 t h10 h2 h0 h1
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h13 : ¬ p true 3 5 := fun t => c363 h h7 _x24 t h3 h6 h5
  have h14 : ¬ p true 3 6 := fun t => c369 h h12 _x24 t h5 h6 h3
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13913 h _x24 _x33 _x40 t _x41 h12 h3 h5 h7 _x29 h6)
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h17 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h18 : ¬ p true 0 1 := fun t => c411 h h7 t h3 _x40 h15 h5
  have h19 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h18)
  have h20 : ¬ p false 5 6 := fun t => c508 h h9 h19 h2 h16 t h1
  have h21 : ¬ p false 2 4 := fun t => c182 h h9 h19 h0 h17 h10 t
  have h22 : ¬ p false 4 5 := fun t => c540 h h9 h19 h0 h17 h16 t
  exact c1524 h h11 _x7 h21 h4 _x5 _x10 h22 h20
theorem c13947 (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x23 : p true 0 2) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c1655 h _x24 _x29 _x33 t _x25 _x30 _x34 _x41)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1660 h _x24 _x29 _x33 t _x25 _x30 _x34 _x41)
  exact c315 h _x27 _x23 _x28 _x31 h1 h0
theorem c13948 (_x21 : ¬ p false 5 6) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1524 h _x2 _x7 _x13 _x15 _x5 _x10 t _x21)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1525 h _x2 _x7 _x13 _x15 _x5 _x10 t _x21)
  exact c544 h _x3 _x1 _x11 _x20 h0 h1
theorem c13949 (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : ¬ p true 1 4 := fun t => c499 h h2 h1 _x40 t h0 h4
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p true 0 4 := fun t => c483 h h2 t _x40 h7 h0 h4
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h15 : ¬ p false 0 2 := fun t => c204 h h9 t h14 h13 h11 h10
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c13946 h t _x33 _x40 _x41 _x5 _x10 _x37 _x29 _x7
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13947 h t h17 h16 _x33 h5 h8 _x41 h7 h2 _x29 h0)
  have h20 : ¬ p true 0 1 := fun t => c411 h h2 t h7 _x40 h19 h4
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c186 h h18 h21 h11 h10 t h14
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c13948 h t h22 h21 h18 h15 h10 h11 _x5 _x10 h3 _x7)
  have h24 : ¬ p false 3 5 := fun t => c524 h h18 h21 h6 h10 h23 t
  have h25 : ¬ p false 4 5 := fun t => c548 h h18 h21 h11 h23 t h12
  exact c1526 h h15 _x7 h22 h3 _x5 _x10 h24 h25
theorem c13950 (_x24 : p true 0 3) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x31 : p true 1 5) (_x15 : ¬ p false 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 3 6 := fun t => c371 h _x27 h0 _x31 h1 _x33 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h5 : ¬ p true 1 4 := fun t => c499 h _x27 h0 _x40 t h1 h4
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 h1 h4
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 h1 h4
  have h10 : ¬ p true 5 6 := fun t => c355 h _x27 _x24 _x33 h1 _x31 t
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : ¬ p false 0 1 := fun t => c546 h h8 t _x11 h12 h11 _x16
  have h14 : ¬ p false 0 3 := fun t => c576 h h8 t h11 h12 _x11 h6
  have h15 : ¬ p false 0 6 := fun t => c586 h t h8 h6 _x8 h11 h12
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h17 : ¬ p true 2 4 := fun t => c67 h _x24 h16 _x31 _x40 t _x33
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : ¬ p false 2 5 := fun t => c824 h h6 _x8 h3 h12 t h18
  have h20 : ¬ p false 2 3 := fun t => c826 h _x11 h6 h18 t h11 h12
  exact c924 h h13 h14 _x5 h15 _x7 h20 h19 _x15
theorem c13951 (_x21 : ¬ p false 5 6) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c1529 h _x2 _x7 _x12 _x15 _x5 _x10 t _x21)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c1530 h _x2 _x7 _x12 _x15 _x5 _x10 t _x21)
  exact c544 h _x3 _x1 _x11 _x20 h0 h1
theorem c13952 (_x34 : ¬ p true 2 4) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c13949 h t _x40 _x41 _x5 _x10 _x37 _x29 _x7)
  have h7 : ¬ p true 0 3 := fun t => c13950 h t h6 _x40 h5 _x5 h4 h3 h2 h1 h0 _x7
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 3 6 := fun t => c371 h h2 h9 h4 h10 h6 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h13 : ¬ p true 0 4 := fun t => c483 h h2 t _x40 h4 h10 h12
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p true 1 4 := fun t => c499 h h2 h9 _x40 t h10 h12
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c1650 h h7 _x29 t h11 h13 h15 _x34 _x41)
  have h19 : ¬ p false 0 2 := fun t => c216 h h8 t h17 h16 h5 h0
  have h20 : ¬ p true 0 1 := fun t => c291 h h2 t h4 h18 h6 h12
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p false 2 3 := fun t => c186 h h8 h21 h5 h16 h17 t
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c13951 h t h22 h21 h19 h8 h16 h5 _x5 _x10 h3 _x7)
  have h24 : ¬ p false 3 5 := fun t => c546 h h14 h21 h5 h23 t h1
  have h25 : ¬ p false 4 5 := fun t => c548 h h8 h21 h5 h23 t h1
  exact c1531 h h19 _x7 h22 h3 _x5 _x10 h24 h25
theorem c13953 (_x21 : ¬ p false 5 6) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13948 h _x21 t _x1 _x3 _x2 _x20 _x11 _x5 _x10 _x15 _x7)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c13951 h _x21 t _x1 _x2 _x3 _x20 _x11 _x5 _x10 _x15 _x7)
  exact c186 h _x3 _x1 _x11 _x20 h0 h1
theorem c13954 (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 4 := fun t => c483 h h5 t _x40 h2 h8 h4
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c13949 h t _x40 _x41 _x5 _x10 _x37 _x29 _x7)
  have h12 : ¬ p true 0 3 := fun t => c13950 h t h11 _x40 h1 _x5 h2 h3 h5 h6 h7 _x7
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13952 h t _x40 _x41 _x5 _x10 _x37 _x29 _x7)
  have h15 : ¬ p true 0 1 := fun t => c411 h h5 t h2 _x40 h14 h4
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c4881 h h10 h13 h16 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c13953 h t h16 _x7 h13 h17 h0 h1 _x5 _x10 h3)
  have h19 : ¬ p false 3 5 := fun t => c546 h h10 h16 h1 h18 t h6
  have h20 : ¬ p false 4 5 := fun t => c548 h h13 h16 h1 h18 t h6
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c1526 h h17 _x7 t h3 _x5 _x10 h19 h20)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c1531 h h17 _x7 t h3 _x5 _x10 h19 h20)
  exact c186 h h13 h16 h1 h0 h21 h22
theorem c13955 (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x12 : p false 2 3) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 5 6 := fun t => c13924 h _x34 _x41 _x24 t _x26 _x31 _x36 _x27 _x29 _x28
  have h3 : ¬ p false 5 6 := fun t => c790 h _x11 h0 _x12 h1 _x19 t
  exact c21 h h3 h2
theorem c13956 (_x3 : p false 0 3) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x18 : p false 3 6) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c560 h t _x3 _x8 _x11 _x21 _x19
  have h1 : ¬ p false 0 6 := fun t => c550 h t _x3 _x8 _x9 _x19 _x21
  have h2 : ¬ p false 0 1 := fun t => c520 h _x3 t _x9 _x19 _x21 _x18
  exact c918 h h2 h0 _x5 h1 _x7 _x13 _x14 _x15
theorem c13957 (_x1 : ¬ p false 0 1) (_x3 : ¬ p false 0 3) (_x13 : ¬ p false 2 4) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c923 h _x1 _x3 _x5 t _x7 _x13 _x14 _x15)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c933 h _x1 _x3 t _x5 _x7 _x13 _x14 _x15)
  exact c604 h h0 h1 _x19 _x17 _x8 _x11
theorem c13958 (_x24 : p true 0 3) (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : ¬ p false 2 5 := fun t => c794 h _x11 h0 h3 t h2 h1
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 3 5 := fun t => c363 h h8 _x24 t _x31 h9 h7
  have h11 : ¬ p true 3 6 := fun t => c369 h h5 _x24 t h7 h9 _x31
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13955 h t _x24 h3 h2 _x41 _x11 h5 _x31 h7 h8 _x29 h9)
  have h15 : ¬ p true 1 4 := fun t => c493 h h8 h5 _x31 t h14 h7
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c1639 h _x29 _x33 h10 h11 t h15 _x40 _x41)
  have h18 : ¬ p true 5 6 := fun t => c475 h h8 h17 h14 h9 _x31 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c826 h _x11 h16 t h3 h12 h19
  have h21 : ¬ p false 0 3 := fun t => c13956 h t h20 h19 h16 h13 h4 h2 _x11 _x5 h6 h0 _x7
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c13957 h t h21 h20 h12 h4 h2 _x11 _x5 h6 h0 _x7)
  have h23 : ¬ p false 0 4 := fun t => c540 h t h22 _x11 h13 h12 h2
  have h24 : ¬ p false 0 6 := fun t => c506 h t h22 h0 h12 h2 h1
  exact c913 h h21 h23 _x5 h24 _x7 h20 h4 h6
theorem c13959 (_x34 : ¬ p true 2 4) (_x24 : ¬ p true 0 3) (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : ¬ p false 2 5 := fun t => c794 h _x11 h1 h4 t h3 h2
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h8 : ¬ p false 0 2 := fun t => c216 h h0 t h7 h2 _x11 h1
  have h9 : ¬ p false 0 1 := fun t => c186 h h0 t _x11 h2 h7 h4
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h9 t)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c13894 h t _x24 _x33 _x34 _x41 _x40 h11 _x26 _x36 _x29 _x28)
  have h13 : ¬ p true 1 4 := fun t => c471 h _x27 h12 t _x31 h6 _x36
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c1652 h _x24 _x29 _x33 t h13 _x34 _x40 _x41)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c1657 h _x24 _x29 _x33 t h13 _x34 _x40 _x41)
  exact c315 h _x27 h10 _x28 _x31 h15 h14
theorem c13960 (_x25 : ¬ p true 0 4) (_x30 : ¬ p true 1 4) (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : ¬ p true 0 2 := fun t => c13919 h _x33 t _x30 _x25 _x40 _x41 _x26 _x31 _x36 _x27 _x29 _x28
  have h5 : ¬ p false 0 2 := fun t => c204 h h3 t h0 h2 _x11 h1
  exact c2 h h5 h4
theorem c13961 (_x33 : ¬ p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h10 : ¬ p false 2 5 := fun t => c794 h _x11 h7 h9 t h0 h1
  have h11 : ¬ p true 0 3 := fun t => c13958 h t _x33 _x40 _x41 _x11 _x5 _x31 _x37 _x29 _x7
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13959 h t h11 _x33 _x40 _x41 _x11 h2 _x31 h4 h5 _x29 h8)
  have h14 : ¬ p true 1 4 := fun t => c493 h h5 h2 _x31 t h13 h4
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c13960 h t h14 _x33 _x40 _x41 _x11 h2 _x31 h4 h5 _x29 h8)
  have h17 : ¬ p true 5 6 := fun t => c475 h h5 h16 h13 h8 _x31 t
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c790 h _x11 h7 h9 t h0 h18
  have h20 : ¬ p false 0 4 := fun t => c560 h t h12 h7 _x11 h18 h0
  have h21 : ¬ p false 0 6 := fun t => c550 h t h12 h7 h15 h0 h18
  have h22 : ¬ p false 0 1 := fun t => c548 h h12 t _x11 h18 h0 h6
  exact c918 h h22 h20 _x5 h21 _x7 h19 h10 h3
theorem c13962 (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 0 1 := fun t => c544 h _x3 t _x11 _x20 _x19 _x17
  have h2 : ¬ p false 0 4 := fun t => c560 h t _x3 _x8 _x11 _x21 _x19
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c919 h h1 h2 _x5 t _x7 _x12 _x14 _x15)
  exact c12821 h _x3 _x24 h3 _x21 _x19 _x33 h0 _x20 _x8 h4
theorem c13963 (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 1 := fun t => c546 h _x4 t _x11 _x21 _x17 _x16
  have h1 : ¬ p false 0 6 := fun t => c604 h t _x4 _x19 _x17 _x8 _x11
  exact c924 h h0 _x3 _x5 h1 _x7 _x12 _x14 _x15
theorem c13964 (_x34 : ¬ p true 2 4) (_x24 : p true 0 3) (_x33 : p true 2 3) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : ¬ p true 5 6 := fun t => c355 h h1 _x24 _x33 h0 _x31 t
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c363 h h1 _x24 t _x31 h0 h5
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p false 2 3 := fun t => c13955 h _x34 _x24 t _x19 _x41 _x11 h9 _x31 h5 h1 _x29 h0
  have h14 : ¬ p false 2 5 := fun t => c802 h _x11 h11 h10 h12 t h3
  have h15 : ¬ p false 0 3 := fun t => c13962 h t h14 h13 h3 h7 _x24 _x33 _x19 h8 _x11 _x5 h4 h11 _x7
  have h16 : ¬ p false 0 4 := fun t => c13963 h t h15 h14 h13 h3 h7 _x19 _x11 _x5 h4 h10 h11 _x7
  have h17 : p false 0 1 := Classical.byContradiction (fun t => c934 h t h15 h16 _x5 _x7 h13 h14 h4)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c914 h h15 h16 _x5 t _x7 h13 h14 h4)
  exact c506 h h18 h17 h11 h7 _x19 h8
theorem c13965 (_x12 : p false 2 3) (_x3 : p false 0 3) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c794 h _x11 _x8 _x12 t _x19 _x20
  have h1 : ¬ p false 2 4 := fun t => c826 h _x11 _x9 t _x12 _x17 _x21
  exact c13956 h _x3 h1 _x21 _x9 _x18 h0 _x19 _x11 _x5 _x15 _x8 _x7
theorem c13966 (_x3 : p false 0 3) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x18 : p false 3 6) (_x33 : p true 2 3) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 1 := fun t => c544 h _x3 t _x11 _x20 _x19 _x17
  have h1 : ¬ p false 0 4 := fun t => c560 h t _x3 _x8 _x11 _x21 _x19
  have h2 : ¬ p false 0 6 := fun t => c574 h t _x3 _x17 _x19 _x9 _x11
  have h3 : ¬ p false 2 3 := fun t => c13965 h t _x3 _x9 _x21 _x17 _x18 _x19 _x20 _x11 _x5 _x15 _x8 _x7
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c13962 h _x3 t h3 _x21 _x17 _x24 _x33 _x19 _x20 _x11 _x5 _x15 _x8 _x7)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c920 h h0 h1 _x5 h2 _x7 h3 t _x15)
  exact c802 h _x11 _x8 _x16 h5 h4 _x21
theorem c13967 (_x12 : p false 2 3) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c794 h _x11 _x8 _x12 t _x19 _x20
  have h1 : ¬ p false 2 4 := fun t => c826 h _x11 _x9 t _x12 _x17 _x21
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c13957 h t _x3 h1 _x17 h0 _x19 _x11 _x5 _x15 _x8 _x7)
  have h3 : ¬ p false 0 4 := fun t => c540 h t h2 _x11 _x18 _x17 _x19
  have h4 : ¬ p false 0 6 := fun t => c506 h t h2 _x8 _x17 _x19 _x20
  exact c913 h _x3 h3 _x5 h4 _x7 h1 h0 _x15
theorem c13968 (_x14 : ¬ p false 2 5) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 0 4 := fun t => c13963 h t _x3 _x14 _x12 _x21 _x17 _x19 _x11 _x5 _x15 _x16 _x8 _x7
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c934 h t _x3 h0 _x5 _x7 _x12 _x14 _x15)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c914 h _x3 h0 _x5 t _x7 _x12 _x14 _x15)
  exact c506 h h2 h1 _x8 _x17 _x19 _x20
theorem c13969 (_x1 : ¬ p false 0 1) (_x13 : ¬ p false 2 4) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x17 : p false 3 5) (_x19 : p false 4 5) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c925 h _x1 _x3 _x5 t _x7 _x12 _x13 _x15)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c935 h _x1 _x3 t _x5 _x7 _x12 _x13 _x15)
  exact c604 h h0 h1 _x19 _x17 _x8 _x11
theorem c13970 (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x18 : p false 3 6) (_x33 : p true 2 3) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 3 := fun t => c13966 h t _x9 _x21 _x17 _x24 _x18 _x33 _x19 _x20 _x11 _x5 _x15 _x16 _x8 _x7
  have h1 : ¬ p false 2 3 := fun t => c13967 h t h0 _x9 _x21 _x17 _x18 _x19 _x20 _x11 _x5 _x15 _x8 _x7
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c13968 h t h1 h0 _x21 _x17 _x19 _x20 _x11 _x5 _x15 _x16 _x8 _x7)
  have h3 : ¬ p false 2 4 := fun t => c802 h _x11 _x8 _x16 t h2 _x21
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c13969 h t h3 h1 h0 _x17 _x19 _x11 _x5 _x15 _x8 _x7)
  have h5 : ¬ p false 0 4 := fun t => c540 h t h4 _x11 _x18 _x17 _x19
  have h6 : ¬ p false 0 6 := fun t => c506 h t h4 _x8 _x17 _x19 _x20
  exact c915 h h0 h5 _x5 h6 _x7 h1 h3 _x15
theorem c13971 (_x24 : p true 0 3) (_x33 : p true 2 3) (_x19 : p false 4 5) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 6 := fun t => c371 h h1 h0 _x31 h2 _x33 t
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p true 3 5 := fun t => c363 h h1 _x24 t _x31 h2 h7
  have h11 : ¬ p true 5 6 := fun t => c355 h h1 _x24 _x33 h2 _x31 t
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13964 h t _x24 _x33 _x19 _x41 _x11 _x5 _x31 _x37 _x29 _x7)
  have h15 : ¬ p true 1 4 := fun t => c493 h h1 h0 _x31 t h14 h7
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  exact c13970 h h16 h13 _x7 h12 _x24 h4 _x33 _x19 h5 _x11 _x5 h6 h8 h9
theorem c13972 (_x34 : ¬ p true 2 4) (_x21 : ¬ p false 5 6) (_x41 : ¬ p true 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h3 : ¬ p true 4 5 := fun t => c13954 h t _x41 _x5 _x10 _x37 _x29 _x7
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c13961 h t h3 _x41 h2 _x5 h1 _x37 _x29 _x7)
  have h6 : ¬ p true 0 3 := fun t => c13971 h t h5 h4 _x41 h2 _x5 h1 _x37 _x29 _x7
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 3 6 := fun t => c371 h h9 h8 h1 h10 h5 t
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h17 : ¬ p false 0 2 := fun t => c216 h h7 t h16 h12 h2 h15
  have h18 : ¬ p false 0 1 := fun t => c13953 h _x21 t _x7 h7 h17 h12 h2 _x5 _x10 h13
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c291 h h9 h19 h1 t h5 h14
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c1648 h h6 _x29 h20 h11 t _x34 h3 _x41)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1647 h h6 _x29 h20 h11 t _x34 h3 _x41)
  exact c469 h h8 h21 h22 h10 h14 h0
theorem c13973 (_x21 : ¬ p false 5 6) (_x41 : ¬ p true 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h2 : ¬ p true 4 5 := fun t => c13954 h t _x41 _x5 _x10 _x37 _x29 _x7
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c13961 h t h2 _x41 h1 _x5 h0 _x37 _x29 _x7)
  have h5 : ¬ p true 0 3 := fun t => c13971 h t h4 h3 _x41 h1 _x5 h0 _x37 _x29 _x7
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 3 6 := fun t => c371 h h8 h7 h0 h9 h4 t
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h12 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13972 h t _x21 _x41 _x5 _x10 _x37 _x29 _x7)
  have h16 : ¬ p true 1 4 := fun t => c493 h h8 h7 h0 t h15 h13
  have h17 : ¬ p true 0 4 := fun t => c475 h h8 t h15 h9 h0 h14
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c1649 h h5 _x29 t h10 h17 h16 h2 _x41)
  have h20 : ¬ p true 0 1 := fun t => c291 h h8 t h0 h19 h4 h13
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h20)
  have h22 : ¬ p false 0 2 := fun t => c4881 h h18 h6 h21 t
  exact c13953 h _x21 h21 _x7 h6 h22 h11 h1 _x5 _x10 h12
theorem c13974 (_x34 : ¬ p true 2 4) (_x38 : ¬ p true 3 5) (_x21 : p false 5 6) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 0 4 := fun t => c560 h t h1 h0 _x11 _x21 h2
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c1647 h _x24 _x29 _x38 _x39 t _x34 _x40 _x41)
  have h7 : ¬ p false 2 5 := fun t => c802 h _x11 h0 _x16 h5 t _x21
  have h8 : ¬ p true 2 5 := fun t => c471 h _x27 h4 h6 _x31 t _x36
  exact c14 h h7 h8
theorem c13975 (_x41 : ¬ p true 4 6) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h10 : ¬ p true 4 5 := fun t => c13954 h t _x41 _x5 _x10 _x37 _x29 _x7
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c13961 h t h10 _x41 h0 _x5 h2 _x37 _x29 _x7)
  have h13 : ¬ p true 3 6 := fun t => c371 h h5 h1 h2 h8 h12 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p true 0 3 := fun t => c13971 h t h12 h11 _x41 h0 _x5 h2 _x37 _x29 _x7
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c13973 h t _x41 _x5 _x10 _x37 _x29 _x7)
  have h18 : ¬ p false 0 4 := fun t => c560 h t h16 h7 h0 h17 h11
  have h19 : ¬ p false 0 1 := fun t => c548 h h16 t h0 h17 h11 h6
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c1 h h19 t)
  have h21 : ¬ p true 3 5 := fun t => c291 h h5 h20 h2 t h12 h4
  have h22 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h21)
  have h23 : p true 2 4 := Classical.byContradiction (fun t => c13974 h t h21 h17 h15 h13 h10 _x41 h0 h2 h4 h5 h6 _x29)
  have h24 : ¬ p true 1 4 := fun t => c493 h h5 h1 h2 t h23 h4
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  have h26 : ¬ p false 0 6 := fun t => c550 h t h16 h7 h25 h11 h17
  have h27 : ¬ p false 2 3 := fun t => c13965 h t h16 h25 h17 h22 h14 h11 h9 h0 _x5 h3 h7 _x7
  have h28 : p false 2 5 := Classical.byContradiction (fun t => c919 h h19 h18 _x5 h26 _x7 h27 t h3)
  have h29 : p false 2 4 := Classical.byContradiction (fun t => c920 h h19 h18 _x5 h26 _x7 h27 t h3)
  exact c802 h h0 h7 h6 h29 h28 h17
theorem c13976 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x11 : p false 1 6) (_x26 : p true 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 _x36 _x28 _x31
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h2 : ¬ p true 2 4 := fun t => c491 h _x27 _x26 _x31 _x28 t _x41
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c391 h _x26 t _x28 _x36 _x41 _x40
  have h5 : ¬ p true 0 2 := fun t => c435 h _x27 t _x28 _x31 _x40 _x41
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : ¬ p false 3 6 := fun t => c184 h h7 h6 _x11 t _x16 h3
  have h9 : ¬ p false 0 3 := fun t => c4881 h h1 t h6 h7
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  exact c369 h _x26 h11 h10 _x36 _x28 _x31
theorem c13977 (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c13975 h t _x5 _x10 _x37 _x29 _x7)
  have h6 : ¬ p true 0 4 := fun t => c489 h h2 t h5 h4 h1 h0
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h12 : ¬ p true 4 5 := fun t => c13976 h t h5 h8 h2 h0 h4 h11 h10 h1
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p true 3 5 := fun t => c363 h h11 _x24 t h0 h1 h4
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : ¬ p false 0 6 := fun t => c604 h t h7 h13 h15 h9 h8
  have h17 : ¬ p true 3 6 := fun t => c369 h h2 _x24 t h4 h1 h0
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 0 1 := fun t => c540 h h7 t h8 h18 h15 h13
  have h20 : ¬ p true 2 4 := fun t => c491 h h11 h2 h0 h1 t h5
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h23 : ¬ p false 5 6 := fun t => c13942 h _x24 _x33 h12 h5 t h2 h0 h4 h11 _x29 h1
  have h24 : p true 1 4 := Classical.byContradiction (fun t => c1641 h _x29 _x33 h14 h17 h6 t h20 h12)
  have h25 : ¬ p true 2 5 := fun t => c495 h h11 h2 t h1 h24 h5
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h25)
  have h27 : ¬ p false 4 6 := fun t => c794 h h8 h9 h22 h26 h13 t
  have h28 : ¬ p false 1 4 := fun t => c830 h h8 t h21 h26 h15 h18
  exact c1374 h h19 _x7 h28 _x10 h16 h3 h27 h23
theorem c13978 (_x24 : p true 0 3) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c13975 h t _x5 _x10 _x37 _x29 _x7)
  have h9 : ¬ p true 4 5 := fun t => c13976 h t h8 h7 h6 h5 h4 h2 h1 h0
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p true 0 4 := fun t => c489 h h6 t h8 h4 h0 h5
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : ¬ p true 2 4 := fun t => c491 h h2 h6 h5 h0 t h8
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h16 : ¬ p true 3 5 := fun t => c363 h h2 _x24 t h5 h0 h4
  have h17 : ¬ p true 3 6 := fun t => c369 h h6 _x24 t h4 h0 h5
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : ¬ p false 0 1 := fun t => c540 h h12 t h7 h19 h18 h10
  have h21 : ¬ p false 0 6 := fun t => c604 h t h12 h10 h18 h15 h7
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c13977 h t _x24 _x5 _x10 _x37 _x29 _x7)
  have h23 : ¬ p true 5 6 := fun t => c355 h h2 _x24 h22 h0 h5 t
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h23)
  have h25 : ¬ p false 0 3 := fun t => c560 h h12 t h15 h7 h24 h10
  have h26 : ¬ p false 2 5 := fun t => c802 h h7 h15 h1 h14 t h24
  have h27 : ¬ p false 2 3 := fun t => c790 h h7 h15 t h14 h10 h24
  exact c924 h h20 h25 _x5 h21 _x7 h27 h26 h3
theorem c13979 (_x33 : ¬ p true 2 3) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c13975 h t _x5 _x10 _x37 _x29 _x7)
  have h8 : ¬ p true 0 4 := fun t => c489 h h4 t h7 h6 h3 h2
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h12 : ¬ p true 4 5 := fun t => c13976 h t h7 h1 h4 h2 h6 h11 h10 h3
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p true 0 3 := fun t => c13978 h t _x5 _x10 _x37 _x29 _x7
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 5 6 := fun t => c560 h h9 h15 h0 h1 t h13
  have h17 : ¬ p true 2 4 := fun t => c491 h h11 h4 h2 h3 t h7
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h20 : p false 0 1 := Classical.byContradiction (fun t => c13908 h _x33 h18 h7 h12 t h15 h16 _x5 _x10 _x37 _x29 _x7)
  have h21 : ¬ p false 3 6 := fun t => c182 h h9 h20 h1 t h19 h18
  have h22 : ¬ p false 2 5 := fun t => c36 h h9 h20 h0 h19 t h13
  have h23 : ¬ p false 0 2 := fun t => c4881 h h9 h15 h20 t
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c18 h h21 t)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c2 h h23 t)
  have h27 : ¬ p true 3 5 := fun t => c315 h h11 h26 h3 h2 t h24
  have h28 : ¬ p true 1 4 := fun t => c495 h h11 h4 h25 h3 t h7
  exact c1661 h h14 _x29 _x33 h27 h8 h28 h17 h12
theorem c13980 (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c13979 h t _x5 _x10 _x37 _x29 _x7)
  have h5 : ¬ p true 3 6 := fun t => c371 h h2 h0 h1 h3 h4 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h9 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c13975 h t _x5 _x10 _x37 _x29 _x7)
  have h12 : ¬ p true 0 4 := fun t => c489 h h0 t h11 h10 h3 h1
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h15 : ¬ p true 4 5 := fun t => c13976 h t h11 h8 h0 h1 h10 h2 h14 h3
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p true 0 3 := fun t => c13978 h t _x5 _x10 _x37 _x29 _x7
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 5 6 := fun t => c560 h h13 h18 h7 h8 t h16
  have h20 : ¬ p true 2 4 := fun t => c491 h h2 h0 h1 h3 t h11
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h23 : ¬ p true 3 5 := fun t => c291 h h2 h22 h1 t h4 h10
  have h24 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h23)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c1651 h h17 _x29 h23 h5 h12 t h20 h15)
  have h26 : ¬ p false 0 6 := fun t => c604 h t h13 h16 h24 h7 h8
  have h27 : ¬ p true 2 5 := fun t => c495 h h2 h0 t h3 h25 h11
  have h28 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h27)
  have h29 : ¬ p false 4 6 := fun t => c810 h h8 h7 h24 h28 h21 t
  have h30 : ¬ p false 1 4 := fun t => c830 h h8 t h21 h28 h24 h6
  exact c1374 h _x1 _x7 h30 _x10 h26 h9 h29 h19
theorem c13981 (_x5 : ¬ p false 0 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c13945 h t _x5 _x10 _x37 _x29 _x7)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c13975 h t _x5 _x10 _x37 _x29 _x7)
  have h10 : ¬ p true 2 4 := fun t => c491 h h3 h7 h0 h6 t h9
  have h11 : ¬ p true 0 4 := fun t => c489 h h7 t h9 h2 h6 h0
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : ¬ p true 4 5 := fun t => c13976 h t h9 h8 h7 h0 h2 h3 h4 h6
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p true 0 3 := fun t => c13978 h t _x5 _x10 _x37 _x29 _x7
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c560 h h13 h17 h5 h8 t h15
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c13979 h t _x5 _x10 _x37 _x29 _x7)
  have h20 : ¬ p true 3 6 := fun t => c371 h h3 h7 h0 h6 h19 t
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c13980 h t _x5 _x10 _x37 _x29 _x7)
  have h23 : ¬ p false 3 5 := fun t => c540 h h13 h22 h8 h21 t h15
  have h24 : ¬ p false 0 2 := fun t => c4881 h h13 h17 h22 t
  have h25 : ¬ p false 2 3 := fun t => c182 h h13 h22 h8 h21 t h12
  exact c1530 h h24 _x7 h25 h1 _x5 _x10 h23 h18
theorem c13982 (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 2 4 := fun t => c383 h h4 h7 h6 t _x40 h0
  have h9 : ¬ p true 0 2 := fun t => c13523 h h0 _x40 t h2 h7 _x32 h4 _x29 h6
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h12 : ¬ p false 3 6 := fun t => c642 h h1 h11 h10 _x20 t _x17
  have h13 : ¬ p false 1 4 := fun t => c90 h h1 h11 h10 t h5 _x17
  have h14 : ¬ p false 0 6 := fun t => c734 h t h1 _x17 _x12 h10 _x20
  exact c1375 h _x1 _x7 h13 _x10 h14 h3 h12 _x21
theorem c13983 (_x13 : p false 2 4) (_x1 : p false 0 1) (_x42 : p true 5 6) (_x4 : p false 0 4) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 _x16 _x13 t
  have h1 : ¬ p false 1 4 := fun t => c46 h _x5 _x1 t _x13 _x12 _x17
  have h2 : ¬ p false 0 2 := fun t => c4666 h _x20 _x12 _x13 h0 _x8 _x4 t _x1
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  exact c431 h _x27 h4 _x28 h3 _x40 _x42
theorem c13984 (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c447 h _x27 t _x34 _x40 _x31 _x32
  exact c3051 h _x26 _x25 h0 _x37 _x33 _x31 _x38 _x34 _x29 _x36 _x40
theorem c13985 (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : ¬ p true 0 4 := fun t => c483 h h4 t _x40 h0 h3 h2
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h5)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c13982 h t _x21 _x40 _x20 _x12 _x32 _x17 _x10 _x37 _x29 _x7)
  exact c13983 h _x13 h11 h10 h6 _x40 _x20 _x12 _x17 h7 h4 h8 h9 h3
theorem c13986 (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 5 := fun t => c363 h h2 _x24 t h3 h6 h5
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 0 4 := fun t => c483 h h2 t _x40 h3 h6 h5
  have h13 : ¬ p true 0 5 := fun t => c13929 h _x40 _x41 _x32 t h3 h5 h2 _x29 h6
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : ¬ p true 2 4 := fun t => c13984 h t h13 h12 _x40 _x33 _x32 h7 h3 h5 h2 _x37 _x29
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c13985 h t h16 _x40 h0 h1 _x32 h8 _x10 _x37 _x29 _x7)
  have h18 : ¬ p false 0 1 := fun t => c508 h h14 t h11 h8 h17 h0
  have h19 : ¬ p false 3 6 := fun t => c708 h h9 h14 h16 h1 t h17
  have h20 : ¬ p false 0 2 := fun t => c624 h h9 t h1 h10 h0 h17
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c1 h h18 t)
  have h22 : p true 3 6 := Classical.byContradiction (fun t => c18 h h19 t)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h24 : ¬ p true 2 5 := fun t => c289 h _x24 h21 h3 t h5 h22
  have h25 : ¬ p true 5 6 := fun t => c13523 h t _x40 h23 h3 h21 _x32 h2 _x29 h6
  exact c13572 h h15 h13 h22 h12 h24 h7 h25 _x24 h23 _x37 h6
theorem c13987 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c728 h _x5 _x4 _x20 t _x12 _x14
  have h1 : ¬ p false 1 4 := fun t => c132 h _x5 _x4 t _x8 _x12 _x14
  exact c1375 h _x1 _x7 h1 _x10 _x6 _x15 h0 _x21
theorem c13988 (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h1 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c1637 h _x29 _x33 h0 h1 t _x34 _x40 _x41)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c1638 h _x29 _x33 h0 h1 t _x34 _x40 _x41)
  exact c471 h _x27 h3 h2 _x31 _x35 _x36
theorem c13989 (_x39 : p true 3 6) (_x25 : p true 0 4) (_x19 : p false 4 5) (_x5 : p false 0 5) (_x42 : p true 5 6) (_x31 : p true 1 5) (_x24 : p true 0 3) (_x28 : p true 1 2) (_x27 : p true 0 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c13511 h _x42 _x25 _x39 _x5 _x24 _x19 t _x31 _x27 _x8 _x28
  have h1 : ¬ p true 0 2 := fun t => c317 h _x24 t _x28 _x31 _x42 _x39
  exact c2 h h0 h1
theorem c13990 (_x34 : ¬ p true 2 4) (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 3 5 := fun t => c363 h h5 _x24 t h6 h9 h8
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p true 2 5 := fun t => c13988 h t _x34 h0 h1 _x40 _x41 _x33 _x24 h6 h8 h5 _x29 h9
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c13987 h h14 t _x6 _x1 _x21 h3 h4 h11 _x10 h7 h12 _x7
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c13989 h t h16 h2 h11 h1 h6 _x24 h9 h5 h12
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c1637 h _x29 _x33 h10 h17 t _x34 _x40 _x41)
  have h20 : ¬ p false 0 2 := fun t => c630 h h11 t h4 h18 h3 h2
  have h21 : ¬ p true 0 2 := fun t => c465 h h16 t h8 h1 h6 h19
  exact c2 h h20 h21
theorem c13991 (_x6 : ¬ p false 0 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 5 := fun t => c363 h h4 _x24 t h5 h8 h7
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13990 h t _x6 _x1 _x21 _x40 _x41 _x33 _x24 _x10 _x37 _x29 _x7)
  have h13 : ¬ p true 0 4 := fun t => c475 h h4 t h12 h8 h5 h1
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c13987 h t h14 _x6 _x1 _x21 h2 h3 h10 _x10 h6 h11 _x7
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c395 h h4 h0 t h12 h16 h1
  have h18 : ¬ p true 3 6 := fun t => c269 h _x24 h0 h8 h16 h1 t
  exact c1639 h _x29 _x33 h9 h18 h13 h17 _x40 _x41
theorem c13992 (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x11 : ¬ p false 1 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p true 4 5 := fun t => c13986 h t _x41 _x33 h0 _x24 _x10 _x37 _x29 _x7
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 3 5 := fun t => c363 h h5 _x24 t h6 h9 h8
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c13991 h t _x1 _x21 h1 _x41 _x33 _x24 _x10 _x37 _x29 _x7)
  have h15 : ¬ p false 0 2 := fun t => c626 h h14 t h4 h11 h2 h3
  exact c13423 h h4 h11 _x11 h12 _x10 _x1 h7 h15 h3 h14 h13
theorem c13993 (_x21 : ¬ p false 5 6) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x11 : ¬ p false 1 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p true 4 5 := fun t => c13986 h t _x41 _x33 h0 _x24 _x10 _x37 _x29 _x7
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 3 5 := fun t => c363 h h5 _x24 t h6 h9 h8
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h14 : ¬ p true 0 5 := fun t => c13925 h _x41 _x24 h13 h0 t h6 h8 h5 _x29 h9
  have h15 : p false 0 1 := Classical.byContradiction (fun t => c13992 h t _x21 _x41 _x33 _x11 _x24 _x10 _x37 _x29 _x7)
  have h16 : ¬ p false 2 4 := fun t => c34 h h11 h15 h12 h4 t h2
  have h17 : ¬ p false 3 6 := fun t => c510 h h11 h15 h12 t h3 h2
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h19 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h20 : ¬ p true 0 4 := fun t => c475 h h5 t h18 h9 h6 h13
  have h21 : ¬ p true 0 2 := fun t => c317 h _x24 t h9 h6 h13 h19
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c1011 h t h21 h20 h14 _x29 _x33 _x37 h10)
  have h24 : ¬ p false 2 5 := fun t => c36 h h22 h15 h12 h4 t h2
  have h25 : ¬ p true 2 5 := fun t => c289 h _x24 h23 h6 t h8 h19
  exact c14 h h24 h25
theorem c13994 (_x39 : p true 3 6) (_x22 : p true 0 1) (_x23 : p true 0 2) (_x21 : p false 5 6) (_x41 : ¬ p true 4 6) (_x12 : p false 2 3) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : ¬ p true 0 5 := fun t => c369 h t _x24 _x39 _x36 _x28 _x31
  have h2 : ¬ p true 5 6 := fun t => c317 h _x24 _x23 _x28 _x31 t _x39
  have h3 : ¬ p true 2 5 := fun t => c333 h _x24 _x23 t _x31 _x32 _x39
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c796 h t _x8 _x12 h4 _x21 h0
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 2 4 := fun t => c213 h _x24 _x23 t h6 _x32 _x39
  have h8 : ¬ p true 0 4 := fun t => c249 h t _x24 _x39 _x36 _x28 h6
  exact c10696 h h8 h3 _x38 _x23 h2 _x36 _x39 _x41 _x22 h7 h1
theorem c13995 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x2 : ¬ p false 0 2) (_x21 : p false 5 6) (_x20 : p false 4 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 2 5 := fun t => c728 h _x5 _x4 _x20 _x18 _x12 t
  have h1 : ¬ p false 2 4 := fun t => c708 h _x5 _x4 t _x12 _x18 _x21
  have h2 : ¬ p false 1 4 := fun t => c588 h _x5 _x4 t _x8 _x18 _x21
  exact c1168 h _x1 h2 _x10 _x11 _x2 h1 h0 _x15
theorem c13996 (_x35 : p true 2 5) (_x25 : p true 0 4) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c479 h _x27 _x25 t _x35 _x31 _x32
  have h1 : ¬ p true 1 4 := fun t => c471 h _x27 _x25 t _x31 _x35 _x36
  exact c1637 h _x29 _x33 _x38 _x39 h1 h0 _x40 _x41
theorem c13997 (_x41 : ¬ p true 4 6) (_x33 : ¬ p true 2 3) (_x11 : ¬ p false 1 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 5 := fun t => c363 h h2 _x24 t h3 h6 h5
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h13 : ¬ p true 4 5 := fun t => c13986 h t _x41 _x33 h1 _x24 _x10 _x37 _x29 _x7
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c13993 h t _x41 _x33 _x11 _x24 _x10 _x37 _x29 _x7)
  have h15 : ¬ p false 0 2 := fun t => c624 h h9 t h0 h10 h12 h14
  have h16 : ¬ p false 0 1 := fun t => c504 h h9 t h11 h10 h12 h14
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h18 : ¬ p false 0 6 := fun t => c13423 h h0 h8 _x11 h9 _x10 h16 h4 h15 h12 t h10
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1 h h16 t)
  have h20 : ¬ p true 3 6 := fun t => c13994 h t h19 h17 h14 _x41 h0 h1 h7 _x24 h3 h5 h11 h6
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h22 : ¬ p false 0 4 := fun t => c13995 h t h21 h16 h15 h14 h12 h0 _x11 h9 _x10 h4 h11
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h22 t)
  have h24 : ¬ p true 2 5 := fun t => c13996 h t h23 h20 h13 _x41 _x33 h1 h7 h3 h5 h2 _x29
  have h25 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  have h26 : ¬ p false 1 4 := fun t => c796 h t h11 h0 h25 h14 h12
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h26 t)
  have h28 : p false 0 3 := Classical.byContradiction (fun t => c878 h h15 t h22 h18 _x7 h26 _x10 _x11)
  have h29 : ¬ p true 5 6 := fun t => c465 h h23 h17 h5 t h3 h27
  have h30 : ¬ p false 2 4 := fun t => c672 h h9 h28 h0 t h12 h14
  have h31 : p true 0 5 := Classical.byContradiction (fun t => c1688 h _x29 _x33 _x37 h20 t h24 h13 h29)
  have h32 : p true 2 4 := Classical.byContradiction (fun t => c13 h h30 t)
  exact c481 h h31 h23 h32 h5 h1 h3
theorem c13998 (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x20 : p false 4 6) (_x22 : p true 0 1) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h3 : ¬ p true 0 4 := fun t => c409 h t _x22 _x31 _x35 _x36 _x41
  have h4 : ¬ p true 3 6 := fun t => c269 h _x24 _x22 _x28 _x35 _x42 t
  have h5 : ¬ p true 2 4 := fun t => c407 h _x27 _x22 _x31 _x35 t _x41
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c1641 h _x29 _x33 h2 h4 h3 t h5 _x40)
  have h8 : ¬ p false 0 2 := fun t => c630 h _x5 t h1 h6 _x20 h0
  have h9 : ¬ p true 0 2 := fun t => c405 h t _x22 h7 _x41 _x42 _x35
  exact c2 h h8 h9
theorem c13999 (_x20 : p false 4 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 3 5 := fun t => c363 h h3 _x24 t h4 h7 h6
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p true 4 5 := fun t => c13982 h _x1 _x21 t _x20 h2 _x32 h9 _x10 _x37 _x29 _x7
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p true 2 5 := fun t => c13998 h t h13 _x20 h0 h1 _x41 _x33 _x24 h10 h4 h6 h3 _x29 h7
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 6 := fun t => c730 h t h10 h16 h2 h11 _x20
  have h18 : ¬ p false 0 4 := fun t => c13987 h h16 t h17 _x1 _x21 _x20 h2 h10 _x10 h5 h12 _x7
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 3 6 := fun t => c13989 h t h19 h14 h10 h1 h4 _x24 h7 h3 h12
  have h21 : ¬ p true 0 2 := fun t => c437 h h19 t h7 h4 h1 _x41
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h20)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  exact c630 h h10 h23 h2 h22 _x20 h14
theorem c14000 (_x40 : p true 4 5) (_x4 : p false 0 4) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 0 5 := fun t => c391 h t h0 h7 h4 _x41 _x40
  have h9 : ¬ p true 2 5 := fun t => c387 h h5 h0 h7 t _x40 _x41
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c132 h h2 _x4 t h6 h1 h10
  have h12 : ¬ p false 0 6 := fun t => c12185 h _x37 h8 _x33 h4 _x4 h10 h1 _x17 _x10 _x1 _x20 _x7 _x29 t
  exact c1374 h _x1 _x7 h11 _x10 h12 h3 _x20 _x21
theorem c14001 (_x39 : p true 3 6) (_x4 : p false 0 4) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 3 5 := fun t => c363 h h3 _x24 t h4 h7 h6
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p true 0 5 := fun t => c369 h t _x24 _x39 h6 h7 h4
  have h12 : ¬ p true 0 2 := fun t => c317 h _x24 t h7 h4 h1 _x39
  have h13 : ¬ p true 2 5 := fun t => c289 h _x24 h0 h4 t h6 _x39
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : ¬ p false 1 4 := fun t => c102 h _x4 h14 h15 h9 h10 t
  have h17 : ¬ p false 0 6 := fun t => c12185 h _x37 h11 _x33 h6 _x4 h15 h2 h9 _x10 _x1 _x20 _x7 _x29 t
  exact c1374 h _x1 _x7 h16 _x10 h17 h5 _x20 _x21
theorem c14002 (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 0 4 := fun t => c409 h t h2 h7 _x35 h9 _x41
  have h13 : ¬ p true 2 4 := fun t => c407 h h10 h2 h7 _x35 t _x41
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c1641 h _x29 _x33 _x38 _x39 h12 t h13 _x40)
  have h16 : ¬ p false 0 6 := fun t => c738 h t h6 h1 h14 h4 h0
  have h17 : ¬ p true 0 2 := fun t => c405 h t h2 h15 _x41 h3 _x35
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c1374 h _x1 _x7 t _x10 h16 h8 _x20 _x21)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  exact c90 h h6 h19 h14 h18 h11 h5
theorem c14003 (_x4 : p false 0 4) (_x20 : ¬ p false 4 6) (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 3 5 := fun t => c363 h h1 _x24 t h2 h5 h4
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p true 4 5 := fun t => c14000 h t _x4 _x20 _x1 _x21 _x41 _x33 h7 _x10 _x37 _x29 _x7
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p true 3 6 := fun t => c14001 h t _x4 _x20 _x1 _x21 _x33 _x24 _x10 _x37 _x29 _x7
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p true 2 5 := fun t => c14002 h t h12 h10 _x20 _x1 _x21 _x41 _x33 h6 _x10 _x37 _x29 _x7
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h16 : ¬ p false 1 4 := fun t => c132 h h8 _x4 t h9 h0 h15
  have h17 : ¬ p false 0 6 := fun t => c722 h t _x4 h11 h15 h0 h13
  exact c1374 h _x1 _x7 h16 _x10 h17 h3 _x20 _x21
theorem c14004 (_x1 : ¬ p false 0 1) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 5 := fun t => c363 h h2 _x24 t h3 h6 h5
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 4 6 := fun t => c13999 h t _x1 _x21 _x41 _x33 _x32 _x24 _x10 _x37 _x29 _x7
  have h13 : ¬ p false 0 4 := fun t => c14003 h t h12 _x1 _x21 _x41 _x33 _x24 _x10 _x37 _x29 _x7
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h15 : ¬ p true 2 5 := fun t => c409 h h14 h11 h3 t h5 _x41
  have h16 : ¬ p true 0 2 := fun t => c437 h h14 t h6 h3 h0 _x41
  have h17 : ¬ p true 2 4 := fun t => c475 h h2 h14 t h6 h3 h0
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : ¬ p false 0 6 := fun t => c12208 h _x37 h5 h13 h18 h1 h8 _x10 _x1 h12 _x7 _x29 t
  have h22 : ¬ p false 1 4 := fun t => c90 h h9 h19 h20 t h10 h8
  exact c1374 h _x1 _x7 h22 _x10 h21 h4 h12 _x21
theorem c14005 (_x40 : p true 4 5) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 0 4 := fun t => c483 h h5 t _x40 h2 h6 h4
  have h8 : ¬ p true 0 2 := fun t => c435 h h5 t h6 h2 _x40 _x41
  have h9 : ¬ p false 2 4 := fun t => c13985 h _x21 t _x40 _x20 h0 _x32 h1 _x10 _x37 _x29 _x7
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p true 0 5 := fun t => c501 h h5 t _x40 h10 h6 _x32
  exact c3051 h h11 h7 h8 _x37 _x33 h2 _x38 h10 _x29 h4 _x40
theorem c14006 (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c14004 h t _x21 _x41 _x33 _x32 _x24 _x10 _x37 _x29 _x7)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 3 5 := fun t => c363 h h3 _x24 t h4 h7 h6
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h11 : ¬ p true 4 5 := fun t => c14005 h t _x20 _x21 _x41 _x33 _x32 h8 _x10 _x37 _x29 _x7
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c34 h h9 h0 h10 h2 t h12
  have h14 : ¬ p false 3 6 := fun t => c510 h h9 h0 h10 t _x20 h12
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : ¬ p true 0 5 := fun t => c13338 h _x41 h7 h4 h15 t _x32 h1 _x37
  have h18 : ¬ p true 0 4 := fun t => c475 h h3 t h15 h7 h4 h1
  have h19 : ¬ p true 0 1 := fun t => c149 h _x24 t h7 h15 _x41 h16
  have h20 : ¬ p true 0 2 := fun t => c317 h _x24 t h7 h4 h1 h16
  exact c1011 h h19 h20 h18 h17 _x29 _x33 _x37 h8
theorem c14007 (_x39 : p true 3 6) (_x23 : ¬ p true 0 2) (_x25 : ¬ p true 0 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x24 : p true 0 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c369 h t _x24 _x39 _x36 _x28 _x31
  have h1 : ¬ p true 0 1 := fun t => c533 h _x24 t _x31 _x40 _x41 _x39
  exact c1011 h h1 _x23 _x25 h0 _x29 _x33 _x37 _x38
theorem c14008 (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c435 h _x27 t _x28 _x31 _x40 _x41
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 _x28 _x36
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p true 1 4 := fun t => c13308 h _x27 _x31 _x36 t _x35 _x40 _x41 _x28 _x29
  have h5 : ¬ p true 0 1 := fun t => c387 h _x27 t _x28 _x35 _x40 _x41
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : ¬ p true 2 4 := fun t => c3394 h h2 h0 h5 _x33 _x39 _x40 _x29 _x37 _x32 t _x28
  have h8 : ¬ p false 2 4 := fun t => c90 h _x5 h1 t h6 h3 _x17
  exact c13 h h8 h7
theorem c14009 (_x40 : p true 4 5) (_x1 : p false 0 1) (_x42 : p true 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 _x28 _x36
  have h6 : ¬ p true 0 2 := fun t => c435 h _x27 t _x28 _x31 _x40 _x41
  have h7 : ¬ p true 3 6 := fun t => c14007 h t h6 h5 _x40 _x41 _x33 h1 _x24 _x31 _x36 _x37 _x29 _x28
  have h8 : ¬ p true 2 5 := fun t => c14008 h t h7 _x40 _x41 _x33 _x32 h2 _x5 _x31 _x36 _x27 _x37 _x29 _x28
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c38 h _x5 _x1 h4 h3 t h9
  have h11 : ¬ p false 1 4 := fun t => c50 h _x5 _x1 t h3 h0 h9
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  exact c3898 h _x37 _x31 _x28 _x33 _x40 _x29 _x36 h12 h13 h1 _x32 _x42
theorem c14010 (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x11 : ¬ p false 1 6) (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c13997 h t _x33 _x11 _x24 _x10 _x37 _x29 _x7)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c13443 h t _x37 _x29 _x7)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p false 2 6 := fun t => c13889 h t _x37 _x29 _x7
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 3 5 := fun t => c363 h h3 _x24 t h4 h7 h6
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c13981 h t _x10 _x37 _x29 _x7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c14004 h t _x21 h0 _x33 h2 _x24 _x10 _x37 _x29 _x7)
  have h14 : ¬ p false 4 6 := fun t => c14006 h t _x21 h0 _x33 h2 _x24 _x10 _x37 _x29 _x7
  have h15 : ¬ p true 4 5 := fun t => c14009 h t h13 h12 h0 _x33 h2 _x24 h10 h4 h6 h3 _x37 _x29 h7
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c34 h h10 h13 h11 h1 t h16
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c13338 h h0 h7 h4 h18 t h2 h12 _x37
  have h20 : ¬ p true 0 4 := fun t => c475 h h3 t h18 h7 h4 h12
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : ¬ p false 2 5 := fun t => c36 h h21 h13 h11 h1 t h16
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  have h24 : ¬ p true 0 1 := fun t => c407 h h3 t h4 h23 h18 h0
  have h25 : ¬ p true 1 4 := fun t => c3310 h h19 h20 h24 _x33 t h4 _x37 h0 h8 _x29 h23
  have h26 : p true 0 2 := Classical.byContradiction (fun t => c1011 h h24 t h20 h19 _x29 _x33 _x37 h8)
  have h27 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h25)
  have h28 : ¬ p true 3 6 := fun t => c317 h _x24 h26 h7 h4 h12 t
  have h29 : ¬ p false 0 2 := fun t => c56 h t h13 h27 h16 h9 h1
  have h30 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h28)
  have h31 : p false 0 6 := Classical.byContradiction (fun t => c1574 h h29 _x7 h17 h22 t _x11 h14 _x21)
  exact c518 h h31 h13 h27 h16 h9 h30
theorem c14011 (_x40 : p true 4 5) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c363 h _x27 _x24 t _x31 _x28 _x36
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p true 0 4 := fun t => c483 h _x27 t _x40 _x31 _x28 _x36
  have h4 : ¬ p true 0 2 := fun t => c435 h _x27 t _x28 _x31 _x40 _x41
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h7 : ¬ p true 3 6 := fun t => c14007 h t h4 h3 _x40 _x41 _x33 h0 _x24 _x31 _x36 _x37 _x29 _x28
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p true 2 5 := fun t => c14008 h t h7 _x40 _x41 _x33 _x32 h1 _x5 _x31 _x36 _x27 _x37 _x29 _x28
  have h10 : ¬ p false 2 5 := fun t => c654 h h5 h6 t _x21 h8 h2
  exact c14 h h10 h9
theorem c14012 (_x4 : p false 0 4) (_x39 : p true 3 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x12 : p false 2 3) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 2 4 := fun t => c149 h _x24 h1 h0 t _x41 _x39
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p true 2 5 := fun t => c289 h _x24 h1 h4 t h5 _x39
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c714 h t _x4 _x16 _x12 h7 _x21
  have h9 : ¬ p false 1 4 := fun t => c132 h _x5 _x4 t _x8 _x12 h7
  have h10 : ¬ p false 3 6 := fun t => c708 h _x5 _x4 h3 _x12 t _x21
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c1376 h _x1 _x7 h9 _x10 h8 _x15 h10 t)
  have h13 : ¬ p true 0 2 := fun t => c197 h _x24 t h0 h11 _x41 _x39
  have h14 : ¬ p false 0 2 := fun t => c624 h _x5 t _x12 _x16 h12 _x21
  exact c2 h h14 h13
theorem c14013 (_x39 : p true 3 6) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x24 : p true 0 3) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 2 5 := fun t => c289 h _x24 h0 h1 t h2 _x39
  have h5 : ¬ p true 2 4 := fun t => c149 h _x24 h0 h3 t _x41 _x39
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h4)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h8 : ¬ p false 0 4 := fun t => c14012 h t _x39 _x1 _x21 _x41 _x12 _x24 _x5 _x10 _x15 _x16 _x8 _x7
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c249 h h9 _x24 _x39 h2 h3 t
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 0 2 := fun t => c90 h _x5 t h7 h11 _x8 _x17
  have h13 : ¬ p false 0 3 := fun t => c110 h _x5 t _x8 h11 h7 h6
  have h14 : ¬ p false 3 6 := fun t => c824 h h11 _x8 t _x21 h6 h7
  have h15 : ¬ p false 4 6 := fun t => c796 h h11 _x8 _x12 h6 _x21 t
  exact c1136 h _x1 h12 h13 h8 _x11 _x15 h14 h15
theorem c14014 (_x4 : p false 0 4) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x26 : ¬ p true 0 5) (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p false 2 4 := fun t => c708 h _x5 _x4 t h2 h0 _x21
  have h4 : ¬ p false 0 2 := fun t => c632 h _x4 t h2 h0 _x21 h1
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h3 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h7 : ¬ p true 2 5 := fun t => c407 h _x27 _x22 _x31 t h5 _x41
  have h8 : ¬ p true 5 6 := fun t => c417 h h6 _x22 _x31 t _x41 h5
  exact c1688 h _x29 _x33 _x37 _x39 _x26 h7 _x40 h8
end A5.SevenCert
