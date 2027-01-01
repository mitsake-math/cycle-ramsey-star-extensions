import A5Seven015
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c3727 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1156 h _x22 _x23 t _x26 _x32 _x36 _x39 _x41)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1151 h _x22 _x23 t _x26 _x32 _x36 _x39 _x41)
  exact c129 h h1 h0 _x38 _x35 _x28 _x30
theorem c3728 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c3727 h t _x23 _x22 _x38 h0 _x30 _x32 _x41 _x36 _x35 _x28)
  have h2 : ¬ p true 0 4 := fun t => c133 h h1 t _x30 _x29 _x33 _x35
  have h3 : ¬ p true 0 3 := fun t => c111 h h1 t _x29 _x30 _x34 _x35
  exact c2724 h _x42 _x41 _x37 _x28 _x32 h3 h2 _x30 _x23 _x33 _x22 _x29 _x40
theorem c3729 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3728 h t _x22 _x40 _x38 _x33 _x34 _x37 _x30 _x32 _x29 _x41 _x42 _x36 _x35 _x28)
  have h2 : ¬ p true 0 3 := fun t => c105 h t h1 _x35 _x40 _x30 _x29
  have h3 : ¬ p true 0 5 := fun t => c91 h t h1 _x34 _x30 _x29 _x38
  have h4 : ¬ p true 0 4 := fun t => c103 h t h1 _x35 _x38 _x29 _x30
  exact c1146 h _x22 h2 h4 h3 _x32 _x36 h0 _x41
theorem c3730 (_x10 : p false 1 5) (_x34 : p true 2 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 2 3 := fun t => c328 h _x5 _x2 t h1 h2 _x10
  have h5 : ¬ p false 3 5 := fun t => c340 h _x3 _x2 h3 h2 _x10 t
  have h6 : ¬ p false 4 5 := fun t => c460 h _x4 _x2 h3 h2 _x10 t
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c3729 h t h9 h8 h7 _x34 _x37 _x30 _x32 _x29 _x41 _x42 _x36 _x35 _x28)
  have h11 : ¬ p true 0 3 := fun t => c49 h t h10 _x30 _x34 _x35 h8
  have h12 : ¬ p true 0 4 := fun t => c43 h t h10 _x29 h8 _x35 _x34
  have h13 : ¬ p true 0 5 := fun t => c47 h t h10 _x30 _x34 h7 h8
  have h14 : ¬ p true 0 2 := fun t => c45 h t h10 _x29 h8 h9 _x34
  exact c1141 h h14 h11 h12 h13 _x32 _x36 h0 _x41
theorem c3731 (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3719 h t _x22 _x31 _x34 _x32 _x39 _x30 _x33 _x37 _x41 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c99 h t h0 _x35 _x31 _x29 _x37
  have h2 : ¬ p true 0 5 := fun t => c95 h t h0 _x34 _x37 _x29 _x31
  have h3 : ¬ p true 0 3 := fun t => c101 h t h0 _x35 _x31 _x30 _x37
  exact c1146 h _x22 h3 h1 h2 _x32 _x36 _x39 _x41
theorem c3732 (_x33 : p true 2 3) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3731 h t _x33 _x31 _x34 _x39 _x37 _x30 _x32 _x29 _x41 _x36 _x35 _x28)
  have h3 : ¬ p true 0 4 := fun t => c59 h t h2 _x31 _x35 _x33 _x37
  have h4 : ¬ p true 0 3 := fun t => c61 h t h2 _x31 _x35 _x34 _x37
  have h5 : ¬ p true 0 5 := fun t => c39 h t h2 _x29 _x37 _x34 _x35
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c1141 h t h4 h3 h5 _x32 _x36 _x39 _x41)
  have h7 : ¬ p true 4 5 := fun t => c41 h h6 h2 _x29 _x37 t _x35
  have h8 : ¬ p true 3 5 := fun t => c65 h h6 h2 _x31 t _x37 _x34
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  exact c660 h _x4 _x2 h1 h0 h10 h9
theorem c3733 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3722 h t _x23 _x22 _x39 _x34 _x31 _x37 _x32 _x29 _x41 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c111 h h0 t _x29 _x30 _x34 _x35
  have h2 : ¬ p true 0 4 := fun t => c139 h h0 t _x37 _x29 _x28 _x35
  exact c1161 h _x22 _x23 h1 h2 _x32 _x36 _x39 _x41
theorem c3734 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3733 h t _x22 _x31 _x34 _x39 _x37 _x30 _x32 _x29 _x41 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c99 h t h0 _x35 _x31 _x29 _x37
  have h2 : ¬ p true 0 3 := fun t => c97 h t h0 _x34 _x40 _x31 _x29
  have h3 : ¬ p true 0 5 := fun t => c95 h t h0 _x34 _x37 _x29 _x31
  exact c1146 h _x22 h2 h1 h3 _x32 _x36 _x39 _x41
theorem c3735 (_x34 : p true 2 4) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 1 5 := fun t => c3730 h t _x34 _x37 _x30 _x32 _x29 _x41 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c3732 h t h5 _x34 h0 _x37 _x30 _x32 _x29 _x41 _x36 _x35 _x28 _x4 _x2
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 3 5 := fun t => c726 h _x5 _x4 h2 h3 h7 t
  have h9 : ¬ p false 4 5 := fun t => c630 h _x5 _x2 h7 h1 h2 t
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c3734 h t h11 h5 _x34 h0 _x37 _x30 _x32 _x29 _x41 _x36 _x35 _x28)
  have h13 : ¬ p true 0 3 := fun t => c61 h t h12 h5 _x35 _x34 _x37
  have h14 : ¬ p true 0 5 := fun t => c39 h t h12 _x29 _x37 _x34 _x35
  have h15 : ¬ p true 0 4 := fun t => c43 h t h12 _x29 h10 _x35 _x34
  have h16 : ¬ p true 0 2 := fun t => c53 h t h12 _x30 _x37 h10 _x35
  exact c1141 h h16 h13 h15 h14 _x32 _x36 h0 _x41
theorem c3736 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c3718 h t _x23 _x22 _x31 _x32 h0 _x30 _x33 _x41 _x36 _x35)
  have h2 : ¬ p true 0 4 := fun t => c133 h h1 t _x30 _x29 _x33 _x35
  have h3 : ¬ p true 0 3 := fun t => c115 h h1 t _x33 _x28 _x30 _x40
  exact c2724 h _x42 _x41 _x37 _x28 _x32 h3 h2 _x30 _x23 _x33 _x22 _x29 _x40
theorem c3737 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 6 := fun t => c775 h _x30 _x28 _x35 _x42 t _x37
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3736 h t _x22 _x40 _x33 _x31 _x37 _x30 _x32 _x29 _x41 _x42 _x36 _x35 _x28)
  have h2 : ¬ p true 0 4 := fun t => c85 h t h1 _x33 _x29 _x31 _x40
  have h3 : ¬ p true 0 3 := fun t => c101 h t h1 _x35 _x31 _x30 _x37
  have h4 : ¬ p true 0 5 := fun t => c87 h t h1 _x33 _x37 _x30 _x31
  exact c1146 h _x22 h3 h2 h4 _x32 _x36 h0 _x41
theorem c3738 (_x37 : p true 3 4) (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c3726 h t _x32 _x41 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 1 3 := fun t => c3721 h t _x41 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p true 3 6 := fun t => c775 h h1 _x28 _x35 _x42 t _x37
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p true 2 4 := fun t => c3735 h t _x37 h1 _x32 h4 _x41 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c480 h _x5 _x4 h9 h5 h2 t
  have h11 : ¬ p false 2 3 := fun t => c182 h _x4 _x1 h2 h7 t h9
  have h12 : ¬ p false 3 5 := fun t => c712 h _x5 _x4 h9 h5 h7 t
  have h13 : ¬ p false 4 5 := fun t => c418 h _x5 _x1 h2 h5 h9 t
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c3737 h t h17 h15 h14 _x37 h1 _x32 h4 _x41 _x42 _x36 _x35 _x28)
  have h19 : ¬ p true 0 4 := fun t => c59 h t h18 h14 _x35 h15 _x37
  have h20 : ¬ p true 0 5 := fun t => c51 h t h18 h1 _x37 h15 _x35
  have h21 : ¬ p true 0 2 := fun t => c53 h t h18 h1 _x37 h16 _x35
  have h22 : ¬ p true 0 3 := fun t => c33 h t h18 _x28 _x35 h17 _x37
  exact c1141 h h21 h22 h19 h20 _x32 _x36 h6 _x41
theorem c3739 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3718 h t _x23 _x22 _x31 _x32 _x39 _x30 _x33 _x41 _x36 _x35)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1161 h _x22 _x23 _x24 t _x32 _x36 _x39 _x41)
  exact c133 h h0 h1 _x30 _x29 _x33 _x35
theorem c3740 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3166 h t _x32 _x39 _x38 _x34 _x30 _x33 _x31 _x40 _x36 _x41 _x35 _x29
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3739 h t _x22 h0 _x39 _x33 _x31 _x30 _x32 _x29 _x41 _x36 _x35)
  have h2 : ¬ p true 0 4 := fun t => c85 h t h1 _x33 _x29 _x31 _x40
  have h3 : ¬ p true 0 5 := fun t => c91 h t h1 _x34 _x30 _x29 _x38
  exact c1146 h _x22 h0 h2 h3 _x32 _x36 _x39 _x41
theorem c3741 (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x33 : p true 2 3) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3166 h t _x32 _x39 _x38 _x34 _x30 _x33 _x31 _x40 _x36 _x41 _x35 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c3740 h t _x40 _x39 _x33 _x34 _x31 _x38 _x30 _x32 _x29 _x41 _x36 _x35)
  have h2 : ¬ p true 0 4 := fun t => c37 h t h1 _x29 _x33 _x35 _x40
  have h3 : ¬ p true 0 5 := fun t => c47 h t h1 _x30 _x34 _x33 _x38
  have h4 : ¬ p true 0 2 := fun t => c45 h t h1 _x29 _x38 _x40 _x34
  exact c1141 h h4 h0 h2 h3 _x32 _x36 _x39 _x41
theorem c3742 (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c3721 h t _x41 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h5 : ¬ p false 1 4 := fun t => c3726 h t _x32 _x41 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 3 4 := fun t => c3738 h t _x32 _x41 _x42 _x36 _x35 _x28 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c662 h _x5 _x2 h3 h2 h8 t
  have h10 : ¬ p false 1 5 := fun t => c568 h _x5 _x3 h8 h2 h4 t
  have h11 : ¬ p false 2 4 := fun t => c180 h _x3 _x1 h4 h3 t h8
  have h12 : ¬ p false 2 3 := fun t => c178 h _x4 _x1 h4 h3 t h8
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h17 : ¬ p true 3 6 := fun t => c825 h h6 h1 t _x42 _x35 h15
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c658 h _x5 _x2 h3 h18 h8 t
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  exact c3741 h h20 _x32 h1 h17 _x41 h15 h6 h14 h13 _x36 h16 _x35
theorem c3743 (_x38 : p true 3 5) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x32 : p true 1 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3410 h t _x33 _x28 _x39 _x30 _x40 _x41 _x29 _x37 _x38 _x42 _x32 _x35)
  have h1 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 _x42 _x35 _x33
  have h2 : ¬ p true 0 2 := fun t => c309 h t h0 _x32 _x42 _x38 _x33
  have h3 : ¬ p true 0 6 := fun t => c275 h t h0 _x29 _x33 _x35 _x42
  have h4 : ¬ p true 0 5 := fun t => c303 h t h0 _x32 _x39 _x33 _x35
  exact c1038 h h2 h1 h4 h3 _x30 _x37 _x40 _x41
theorem c3744 (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : ¬ p true 3 4 := fun t => c803 h _x32 _x29 t _x34 _x35 _x42
  have h2 : ¬ p true 4 5 := fun t => c761 h _x29 _x28 _x34 t _x42 _x39
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h4 : ¬ p false 3 5 := fun t => c662 h _x5 _x2 _x15 h0 h3 t
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  exact c3743 h h5 h1 _x28 _x41 _x30 _x33 _x39 _x29 _x35 h2 _x42 _x32
theorem c3745 (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3496 h t _x22 _x31 _x40 _x33 _x41 _x30 _x32 _x42 _x38 _x34 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c325 h t h0 _x33 _x29 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h3 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  exact c1044 h _x22 h3 h1 h2 _x30 _x34 _x40 _x41
theorem c3746 (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 5 := fun t => c664 h _x3 _x2 _x15 h0 h1 t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c3745 h t h3 _x40 _x34 _x31 _x33 _x30 _x32 _x29 _x41 _x42 _x35 _x28)
  have h5 : ¬ p true 0 3 := fun t => c307 h t h4 _x32 _x42 _x35 _x33
  have h6 : ¬ p true 0 2 := fun t => c309 h t h4 _x32 _x42 h3 _x33
  have h7 : ¬ p true 0 6 := fun t => c275 h t h4 _x29 _x33 _x35 _x42
  have h8 : ¬ p true 0 5 := fun t => c303 h t h4 _x32 _x39 _x33 _x35
  exact c1039 h h6 h5 h8 h7 _x30 _x34 _x40 _x41
theorem c3747 (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3500 h t _x22 _x30 _x41 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c325 h t h0 _x33 _x29 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h3 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  exact c1045 h _x22 h3 h1 h2 _x30 _x34 _x37 _x41
theorem c3748 (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 2 3 := fun t => c174 h _x3 _x1 h1 h0 _x15 t
  have h3 : ¬ p false 1 5 := fun t => c462 h _x5 _x2 _x15 h0 h1 t
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h6 : ¬ p true 2 4 := fun t => c3744 h t h4 _x30 _x39 _x32 _x29 _x41 _x42 _x15 _x35 _x28 _x5 _x2
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c3746 h t h6 h5 h4 _x30 _x39 _x32 _x29 _x41 _x42 _x15 _x35 _x28 _x3 _x2)
  have h8 : ¬ p true 3 4 := fun t => c771 h _x32 _x28 _x35 h7 t _x39
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c662 h _x5 _x2 _x15 h0 h9 t
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c3747 h t h11 h8 h6 h5 h4 _x30 _x32 _x29 _x41 _x42 _x35 _x28)
  have h13 : ¬ p true 0 3 := fun t => c307 h t h12 _x32 _x42 _x35 h4
  have h14 : ¬ p true 0 2 := fun t => c309 h t h12 _x32 _x42 h11 h4
  have h15 : ¬ p true 0 6 := fun t => c275 h t h12 _x29 h4 _x35 _x42
  have h16 : ¬ p true 0 5 := fun t => c303 h t h12 _x32 _x39 h4 _x35
  exact c1040 h h14 h13 h16 h15 _x30 h6 h8 _x41
theorem c3749 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x37 : ¬ p true 3 4) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3508 h t _x22 _x41 _x40 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c325 h t h0 _x33 _x29 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h3 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  exact c1042 h _x22 h3 h1 h2 _x34 _x37 _x40 _x41
theorem c3750 (_x9 : p false 1 4) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c3748 h t _x39 _x32 _x29 _x41 _x42 _x15 _x35 _x28 _x5 _x3 _x2 _x1)
  have h2 : ¬ p true 3 4 := fun t => c775 h h1 _x28 _x35 _x42 _x39 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c662 h _x5 _x2 _x15 h0 h3 t
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c825 h h1 _x29 _x39 _x42 _x35 t
  have h7 : ¬ p false 2 3 := fun t => c174 h _x3 _x1 _x9 h0 _x15 t
  have h8 : ¬ p false 1 5 := fun t => c462 h _x5 _x2 _x15 h0 _x9 t
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : ¬ p true 4 5 := fun t => c753 h h1 _x28 h9 _x39 _x42 t
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c3749 h t h11 h10 h9 h5 h2 h6 _x32 _x29 _x41 _x42 _x35 _x28)
  have h13 : ¬ p true 0 3 := fun t => c307 h t h12 _x32 _x42 _x35 h9
  have h14 : ¬ p true 0 2 := fun t => c309 h t h12 _x32 _x42 h5 h9
  have h15 : ¬ p true 0 6 := fun t => c275 h t h12 _x29 h9 _x35 _x42
  have h16 : ¬ p true 0 5 := fun t => c303 h t h12 _x32 _x39 h9 _x35
  exact c1037 h h14 h13 h16 h15 h6 h2 h11 _x41
theorem c3751 (_x39 : p true 3 6) (_x32 : p true 1 6) (_x8 : ¬ p false 1 3) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c3748 h t _x39 _x32 h0 _x41 _x42 _x15 _x35 h2 _x5 _x3 _x2 _x1)
  have h4 : ¬ p true 2 4 := fun t => c825 h h3 h0 _x39 _x42 _x35 t
  have h5 : ¬ p true 3 4 := fun t => c775 h h3 h2 _x35 _x42 _x39 t
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h8 : ¬ p false 3 5 := fun t => c662 h _x5 _x2 _x15 h1 h7 t
  have h9 : ¬ p false 2 5 := fun t => c688 h _x5 _x3 h7 h1 _x15 t
  have h10 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t _x15 h6 h7
  have h11 : ¬ p false 5 6 := fun t => c684 h _x5 _x3 h7 h6 _x15 t
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h13 : ¬ p false 1 4 := fun t => c3750 h t _x39 _x32 h0 _x41 _x42 _x15 _x35 h2 _x5 _x3 _x2 _x1
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c1312 h _x7 _x8 h13 h10 h9 h8 t h11)
  have h15 : ¬ p false 2 3 := fun t => c678 h _x5 _x3 t _x15 h1 h14
  have h16 : ¬ p false 1 5 := fun t => c412 h _x2 _x1 t h14 h1 _x15
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h19 : ¬ p true 4 5 := fun t => c753 h h3 h2 h17 _x39 _x42 t
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c3749 h t h19 h18 h17 h12 h5 h4 _x32 h0 _x41 _x42 _x35 h2)
  have h21 : ¬ p true 0 3 := fun t => c307 h t h20 _x32 _x42 _x35 h17
  have h22 : ¬ p true 0 2 := fun t => c309 h t h20 _x32 _x42 h12 h17
  have h23 : ¬ p true 0 6 := fun t => c275 h t h20 h0 h17 _x35 _x42
  have h24 : ¬ p true 0 5 := fun t => c303 h t h20 _x32 _x39 h17 _x35
  exact c1037 h h22 h21 h24 h23 h4 h5 h19 _x41
theorem c3752 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 4 := fun t => c168 h _x3 _x1 _x9 t _x15 _x18
  have h1 : ¬ p false 3 4 := fun t => c172 h _x2 _x1 _x9 t _x18 _x15
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h1 t)
  exact c803 h _x32 _x29 h3 h2 _x35 _x42
theorem c3753 (_x37 : p true 3 4) (_x30 : p true 1 4) (_x18 : p false 3 6) (_x32 : p true 1 6) (_x8 : ¬ p false 1 3) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : ¬ p true 2 4 := fun t => c803 h _x32 h0 _x37 t _x35 _x42
  have h2 : ¬ p true 2 3 := fun t => c835 h _x32 _x30 _x37 t _x35 _x42
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h5 : ¬ p false 5 6 := fun t => c708 h _x5 _x4 h3 h4 _x18 t
  have h6 : ¬ p false 3 5 := fun t => c712 h _x5 _x4 h3 _x15 _x18 t
  have h7 : ¬ p false 2 5 := fun t => c702 h _x5 _x3 _x18 _x20 h3 t
  have h8 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t _x20 h3 h4
  exact c3574 h _x18 h6 h7 h5 _x8 h4 h8 h3 _x7 _x6 _x5 _x1
theorem c3754 (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x8 : ¬ p false 1 3) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 5 := fun t => c662 h _x5 _x2 _x15 _x20 _x16 t
  have h1 : ¬ p false 1 6 := fun t => c178 h _x4 _x1 t _x15 _x12 _x16
  have h2 : ¬ p false 5 6 := fun t => c624 h _x5 _x2 _x12 _x16 _x20 t
  exact c1312 h _x7 _x8 _x9 h1 _x14 h0 _x19 h2
theorem c3755 (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 2 6 := fun t => c3609 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3686 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 4 6 := fun t => c3717 h t _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c3721 h t h5 h4 h2 _x35 h1 _x5 _x4 _x3 _x2 _x1
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c3742 h t h5 h4 h2 _x35 h1 _x5 _x4 _x3 _x2 _x1)
  have h10 : ¬ p true 3 6 := fun t => c3751 h t h9 h7 h5 h4 h3 _x35 h0 _x5 _x3 _x2 _x1
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c3752 h t h11 h9 h8 h4 h3 _x35 _x3 _x2 _x1
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c3753 h t h13 h11 h9 h7 h6 h4 h3 _x35 h0 _x6 _x5 _x4 _x3 _x1
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : ¬ p false 3 5 := fun t => c662 h _x5 _x2 h3 h6 h15 t
  have h17 : ¬ p false 2 5 := fun t => c688 h _x5 _x3 h15 h6 h3 t
  have h18 : ¬ p false 4 5 := fun t => c658 h _x5 _x2 h3 h11 h15 t
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h20 : ¬ p false 2 3 := fun t => c3754 h t h18 h17 h15 h12 h7 h6 h3 h0 _x5 _x4 _x2 _x1
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 2 4 := fun t => c827 h h9 h13 t h21 h19 h4
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h22)
  have h24 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t h3 h23 h15
  have h25 : ¬ p false 5 6 := fun t => c684 h _x5 _x3 h15 h23 h3 t
  exact c1312 h h0 h7 h12 h24 h17 h16 h18 h25
theorem c3756 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c231 h t _x24 _x29 _x30 _x34 _x36
  have h1 : ¬ p true 0 4 := fun t => c249 h t _x24 _x39 _x36 _x28 _x30
  exact c1100 h _x22 _x23 h1 h0 _x31 _x35 _x38 _x42
theorem c3757 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3756 h t _x23 _x22 _x31 _x38 _x36 _x39 _x29 _x34 _x30 _x42 _x35 _x28
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1110 h _x22 _x23 h0 t _x31 _x35 _x38 _x42)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c1105 h _x22 _x23 h0 t _x31 _x35 _x38 _x42)
  exact c253 h h2 h1 _x30 _x29 _x33 _x36
theorem c3758 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c819 h t _x29 _x39 _x36 _x34 _x40
  have h1 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 _x40 t
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c3757 h t _x22 h0 h1 _x36 _x39 _x33 _x29 _x34 _x30 _x42 _x35 _x28)
  have h3 : ¬ p true 0 6 := fun t => c203 h t h2 _x33 _x29 _x30 _x41
  have h4 : ¬ p true 0 3 := fun t => c225 h t h2 _x36 _x41 _x30 _x29
  have h5 : ¬ p true 0 4 := fun t => c223 h t h2 _x36 _x39 _x29 _x30
  exact c1095 h _x22 h4 h5 h3 h0 _x35 h1 _x42
theorem c3759 (_x40 : p true 4 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 _x40 t
  have h1 : ¬ p true 1 5 := fun t => c819 h t _x29 _x39 _x36 _x34 _x40
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3758 h t _x40 _x36 _x39 _x33 _x29 _x34 _x30 _x41 _x42 _x35 _x28)
  have h3 : ¬ p true 0 6 := fun t => c159 h t h2 _x29 _x37 _x34 _x36
  have h4 : ¬ p true 0 2 := fun t => c161 h t h2 _x29 _x37 _x41 _x36
  have h5 : ¬ p true 0 3 := fun t => c149 h t h2 _x28 _x34 _x41 _x39
  have h6 : ¬ p true 0 4 := fun t => c157 h t h2 _x29 _x33 _x36 _x41
  exact c1090 h h4 h5 h6 h3 h1 _x35 h0 _x42
theorem c3760 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c231 h t _x24 _x29 _x30 _x34 _x36
  have h1 : ¬ p true 0 4 := fun t => c249 h t _x24 _x39 _x36 _x28 _x30
  exact c1099 h _x22 _x23 h1 h0 _x31 _x35 _x40 _x42
theorem c3761 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3760 h t _x23 _x22 _x31 _x40 _x36 _x39 _x29 _x34 _x30 _x42 _x35 _x28
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c3203 h t h0 _x42 _x31 _x30 _x33 _x39 _x34 _x40 _x41 _x35 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c1104 h _x22 _x23 h0 t _x31 _x35 _x40 _x42)
  exact c253 h h2 h1 _x30 _x29 _x33 _x36
theorem c3762 (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3761 h t _x22 _x31 _x40 _x36 _x39 _x33 _x29 _x34 _x30 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c203 h t h0 _x33 _x29 _x30 _x41
  have h2 : ¬ p true 0 3 := fun t => c225 h t h0 _x36 _x41 _x30 _x29
  have h3 : ¬ p true 0 4 := fun t => c223 h t h0 _x36 _x39 _x29 _x30
  exact c1094 h _x22 h2 h3 h1 _x31 _x35 _x40 _x42
theorem c3763 (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c3759 h t _x37 _x36 _x39 _x33 _x29 _x34 _x30 _x41 _x42 _x35 _x28
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c3762 h t _x31 _x28 h0 _x36 _x39 _x33 _x29 _x34 _x30 _x41 _x42 _x35)
  have h2 : ¬ p true 0 6 := fun t => c159 h t h1 _x29 _x37 _x34 _x36
  have h3 : ¬ p true 0 2 := fun t => c161 h t h1 _x29 _x37 _x41 _x36
  have h4 : ¬ p true 0 3 := fun t => c149 h t h1 _x28 _x34 _x41 _x39
  have h5 : ¬ p true 0 4 := fun t => c157 h t h1 _x29 _x33 _x36 _x41
  exact c1089 h h3 h4 h5 h2 _x31 _x35 h0 _x42
theorem c3764 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c231 h t _x24 _x29 _x30 _x34 _x36
  have h1 : ¬ p true 0 4 := fun t => c249 h t _x24 _x39 _x36 _x28 _x30
  exact c1097 h _x22 _x23 h1 h0 _x35 _x38 _x40 _x42
theorem c3765 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3764 h t _x23 _x22 _x38 _x40 _x36 _x39 _x29 _x34 _x30 _x42 _x35 _x28
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1107 h _x22 _x23 h0 t _x35 _x38 _x40 _x42)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c1102 h _x22 _x23 h0 t _x35 _x38 _x40 _x42)
  exact c253 h h2 h1 _x30 _x29 _x33 _x36
theorem c3766 (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c3763 h t _x37 _x36 _x39 _x33 _x29 _x34 _x30 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 3 5 := fun t => c763 h h0 _x28 _x34 _x41 _x39 t
  have h2 : ¬ p true 4 5 := fun t => c3759 h t _x37 _x36 _x39 _x33 _x29 _x34 _x30 _x41 _x42 _x35 _x28
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c3765 h t _x22 h1 h2 _x36 _x39 _x33 _x29 _x34 _x30 _x42 _x35 _x28)
  have h4 : ¬ p true 0 6 := fun t => c203 h t h3 _x33 _x29 _x30 _x41
  have h5 : ¬ p true 0 3 := fun t => c225 h t h3 _x36 _x41 _x30 _x29
  have h6 : ¬ p true 0 4 := fun t => c223 h t h3 _x36 _x39 _x29 _x30
  exact c1092 h _x22 h5 h6 h4 _x35 h1 h2 _x42
theorem c3767 (_x37 : p true 3 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c3759 h t _x37 _x36 _x39 _x33 _x29 _x34 _x30 _x41 _x42 _x35 _x28
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c3763 h t _x37 _x36 _x39 _x33 _x29 _x34 _x30 _x41 _x42 _x35 _x28)
  have h2 : ¬ p true 3 5 := fun t => c763 h h1 _x28 _x34 _x41 _x39 t
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c3766 h t _x37 _x36 _x39 _x33 _x29 _x34 _x30 _x41 _x42 _x35 _x28)
  have h4 : ¬ p true 0 6 := fun t => c159 h t h3 _x29 _x37 _x34 _x36
  have h5 : ¬ p true 0 2 := fun t => c161 h t h3 _x29 _x37 _x41 _x36
  have h6 : ¬ p true 0 3 := fun t => c149 h t h3 _x28 _x34 _x41 _x39
  have h7 : ¬ p true 0 4 := fun t => c157 h t h3 _x29 _x33 _x36 _x41
  exact c1087 h h5 h6 h7 h4 _x35 h2 h0 _x42
theorem c3768 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 3 := fun t => c306 h _x3 _x1 _x11 _x21 _x14 t
  have h1 : ¬ p false 1 3 := fun t => c336 h _x3 _x2 _x14 _x21 _x11 t
  have h2 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 _x11 _x21 _x14 t
  have h3 : ¬ p false 1 4 := fun t => c456 h _x4 _x2 _x14 _x21 _x11 t
  have h4 : ¬ p false 4 6 := fun t => c656 h _x3 _x2 _x14 _x21 t _x16
  have h5 : ¬ p false 3 6 := fun t => c654 h _x4 _x2 _x14 _x21 t _x16
  have h6 : ¬ p false 3 5 := fun t => c546 h _x4 _x1 _x11 _x21 t _x16
  have h7 : ¬ p false 4 5 := fun t => c548 h _x3 _x1 _x11 _x21 t _x16
  exact c1612 h h1 h0 h6 h5 h3 h2 h7 h4
theorem c3769 (_x39 : p true 3 6) (_x37 : p true 3 4) (_x8 : ¬ p false 1 3) (_x9 : ¬ p false 1 4) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 2 3 := fun t => c306 h _x3 _x1 _x11 h1 h0 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 _x11 h1 h0 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : ¬ p true 2 6 := fun t => c3767 h _x37 t _x28 _x39 h3 h4 h6 h7 _x41 _x42 _x35
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c300 h _x3 _x1 _x11 h9 h0 t
  have h11 : ¬ p false 4 5 := fun t => c420 h _x4 _x1 _x11 h9 h0 t
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : ¬ p true 1 5 := fun t => c763 h t _x28 h6 _x41 _x39 h12
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c408 h _x4 _x1 h14 h0 h9 t
  have h16 : ¬ p false 3 6 := fun t => c288 h _x3 _x1 h14 h0 h9 t
  exact c1612 h _x8 h2 h10 h16 _x9 h5 h11 h15
theorem c3770 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c119 h t _x24 _x33 _x34 _x30 _x31
  have h1 : ¬ p true 0 4 := fun t => c117 h t _x24 _x33 _x28 _x31 _x40
  exact c3100 h _x22 h0 h1 _x42 _x39 _x31 _x32 _x36 _x34 _x40 _x29
theorem c3771 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1160 h _x22 _x23 _x24 t _x32 _x36 _x39 _x42)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1155 h _x22 _x23 _x24 t _x32 _x36 _x39 _x42)
  exact c137 h h1 h0 _x34 _x33 _x29 _x31
theorem c3772 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3770 h t _x22 _x40 _x36 _x31 _x39 _x33 _x29 _x34 _x30 _x32 _x42 _x28
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3771 h t h0 _x22 _x36 _x31 _x39 _x33 _x29 _x34 _x32 _x42)
  have h2 : ¬ p true 0 4 := fun t => c85 h t h1 _x33 _x29 _x31 _x40
  have h3 : ¬ p true 0 5 := fun t => c95 h t h1 _x34 _x37 _x29 _x31
  exact c3100 h _x22 h3 h2 _x42 _x39 _x31 _x32 _x36 _x34 _x40 _x29
theorem c3773 (_x32 : ¬ p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 1 4 := fun t => c456 h _x4 _x2 h1 h0 h2 t
  have h4 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 h2 h0 h1 t
  have h5 : ¬ p false 1 3 := fun t => c336 h _x3 _x2 h1 h0 h2 t
  have h6 : ¬ p false 2 3 := fun t => c306 h _x3 _x1 h2 h0 h1 t
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h11 : ¬ p false 3 4 := fun t => c3768 h t h2 h0 h1 _x4 _x3 _x2 _x1
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c3769 h t h12 h5 h3 h2 _x41 _x42 _x35 _x28 _x4 _x3 _x1
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 1 5 := fun t => c332 h _x3 _x2 h1 t h2 h14
  have h16 : ¬ p false 3 5 := fun t => c304 h _x2 _x1 h2 h14 t h1
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h19 : ¬ p true 2 6 := fun t => c847 h h17 h7 _x41 t h10 h18
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c420 h _x4 _x1 h2 h20 h1 t
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c3772 h t h22 h19 h17 h13 h12 h10 h9 h8 h7 _x32 _x42 _x28)
  have h24 : ¬ p true 0 5 := fun t => c47 h t h23 h7 h8 h10 h18
  have h25 : ¬ p true 0 3 := fun t => c29 h t h23 _x28 h8 h22 h18
  have h26 : ¬ p true 0 4 := fun t => c25 h t h23 _x28 h10 h18 h22
  have h27 : ¬ p true 0 2 := fun t => c65 h t h23 h17 h18 h12 h8
  exact c1140 h h27 h25 h26 h24 _x32 h19 h13 _x42
theorem c3774 (_x9 : p false 1 4) (_x33 : p true 2 3) (_x8 : p false 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c586 h _x6 _x4 _x9 _x8 t _x21
  have h1 : ¬ p false 4 5 := fun t => c550 h _x6 _x3 _x8 _x9 t _x21
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c747 h _x32 _x28 _x33 h2 h3 _x41
theorem c3775 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c213 h _x24 t _x34 _x30 _x32 _x39
  have h1 : ¬ p true 0 6 := fun t => c239 h t _x24 _x33 _x34 _x30 _x32
  have h2 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  exact c1099 h _x22 h0 h2 h1 _x31 _x35 _x40 _x42
theorem c3776 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1109 h _x22 _x23 _x24 t _x31 _x35 _x40 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1104 h _x22 _x23 _x24 t _x31 _x35 _x40 _x42)
  exact c251 h h1 h0 _x30 _x28 _x33 _x39
theorem c3777 (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3775 h t _x22 _x31 _x40 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3776 h t h0 _x22 _x31 _x40 _x30 _x39 _x33 _x42 _x35 _x28)
  have h2 : ¬ p true 0 6 := fun t => c207 h t h1 _x33 _x37 _x30 _x32
  have h3 : ¬ p true 0 4 := fun t => c209 h t h1 _x33 _x39 _x32 _x30
  exact c1094 h _x22 h0 h3 h2 _x31 _x35 _x40 _x42
theorem c3778 (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3777 h t _x31 _x40 _x37 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c181 h t h0 _x32 _x36 _x34 _x37
  have h2 : ¬ p true 0 2 := fun t => c173 h t h0 _x30 _x37 _x39 _x36
  have h3 : ¬ p true 0 6 := fun t => c147 h t h0 _x28 _x34 _x37 _x39
  have h4 : ¬ p true 0 4 := fun t => c179 h t h0 _x32 _x36 _x33 _x37
  exact c1089 h h2 h1 h4 h3 _x31 _x35 _x40 _x42
theorem c3779 (_x38 : p true 3 5) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c747 h _x32 _x28 _x33 _x38 t _x41
  have h1 : ¬ p true 1 5 := fun t => c855 h _x32 t _x38 _x33 _x34 _x41
  exact c3778 h h1 h0 _x28 _x37 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35
theorem c3780 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c213 h _x24 t _x34 _x30 _x32 _x39
  have h1 : ¬ p true 0 6 := fun t => c239 h t _x24 _x33 _x34 _x30 _x32
  have h2 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  exact c1100 h _x22 h0 h2 h1 _x31 _x35 _x38 _x42
theorem c3781 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1105 h _x22 _x23 _x24 t _x31 _x35 _x38 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1110 h _x22 _x23 _x24 t _x31 _x35 _x38 _x42)
  exact c261 h h0 h1 _x37 _x33 _x28 _x32
theorem c3782 (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3780 h t _x22 _x31 _x38 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3781 h t h0 _x22 _x31 _x38 _x37 _x33 _x32 _x42 _x35 _x28)
  have h2 : ¬ p true 0 6 := fun t => c207 h t h1 _x33 _x37 _x30 _x32
  have h3 : ¬ p true 0 4 := fun t => c209 h t h1 _x33 _x39 _x32 _x30
  exact c1095 h _x22 h0 h3 h2 _x31 _x35 _x38 _x42
theorem c3783 (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3782 h t _x31 _x38 _x37 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c181 h t h0 _x32 _x36 _x34 _x37
  have h2 : ¬ p true 0 2 := fun t => c173 h t h0 _x30 _x37 _x39 _x36
  have h3 : ¬ p true 0 6 := fun t => c147 h t h0 _x28 _x34 _x37 _x39
  have h4 : ¬ p true 0 4 := fun t => c179 h t h0 _x32 _x36 _x33 _x37
  exact c1090 h h2 h1 h4 h3 _x31 _x35 _x38 _x42
theorem c3784 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c213 h _x24 t _x34 _x30 _x32 _x39
  have h1 : ¬ p true 0 6 := fun t => c239 h t _x24 _x33 _x34 _x30 _x32
  have h2 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  exact c1097 h _x22 h0 h2 h1 _x35 _x38 _x40 _x42
theorem c3785 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1107 h _x22 _x23 _x24 t _x35 _x38 _x40 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1102 h _x22 _x23 _x24 t _x35 _x38 _x40 _x42)
  exact c251 h h1 h0 _x30 _x28 _x33 _x39
theorem c3786 (_x22 : ¬ p true 0 1) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3784 h t _x22 _x40 _x38 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3785 h t h0 _x22 _x40 _x38 _x30 _x39 _x33 _x42 _x35 _x28)
  have h2 : ¬ p true 0 6 := fun t => c207 h t h1 _x33 _x37 _x30 _x32
  have h3 : ¬ p true 0 4 := fun t => c209 h t h1 _x33 _x39 _x32 _x30
  exact c1092 h _x22 h0 h3 h2 _x35 _x38 _x40 _x42
theorem c3787 (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x37 : p true 3 4) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3786 h t _x40 _x38 _x37 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c181 h t h0 _x32 _x36 _x34 _x37
  have h2 : ¬ p true 0 2 := fun t => c173 h t h0 _x30 _x37 _x39 _x36
  have h3 : ¬ p true 0 6 := fun t => c147 h t h0 _x28 _x34 _x37 _x39
  have h4 : ¬ p true 0 4 := fun t => c179 h t h0 _x32 _x36 _x33 _x37
  exact c1087 h h2 h1 h4 h3 _x35 _x38 _x40 _x42
theorem c3788 (_x37 : p true 3 4) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c3779 h t _x37 _x34 _x36 _x30 _x39 _x33 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c3783 h t h0 _x28 _x37 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35)
  have h2 : ¬ p true 4 5 := fun t => c751 h h1 _x28 _x33 _x39 _x41 t
  exact c3787 h h2 h0 _x28 _x37 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35
theorem c3789 (_x16 : p false 3 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x8 : p false 1 3) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c594 h _x6 _x4 _x16 _x8 t _x21
  have h1 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 _x8 _x16 t _x21
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c751 h h2 _x28 _x33 _x39 _x41 h3
theorem c3790 (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c112 h _x4 _x3 _x8 t _x14 _x13
  have h1 : ¬ p false 3 5 := fun t => c42 h _x4 _x1 _x8 t _x14 _x13
  exact c1212 h _x7 _x9 h0 _x11 _x12 _x16 h1 _x18
theorem c3791 (_x8 : p false 1 3) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c3773 h t _x41 _x42 _x35 h0 _x4 _x3 _x2 _x1)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : ¬ p false 2 3 := fun t => c274 h _x6 _x1 _x8 t h3 h2
  have h5 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 h3 h2 t _x8
  have h6 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 _x8 t h2 h3
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : ¬ p false 1 4 := fun t => c3774 h t h7 _x8 h1 _x41 h2 h0 _x6 _x4 _x3
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p false 3 4 := fun t => c3789 h t h8 h7 _x8 _x41 h2 h0 _x6 _x4 _x1
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 2 4 := fun t => c3790 h t h11 h9 h6 h5 h4 _x8 h3 _x7 _x4 _x3 _x1
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c3788 h h12 h14 h0 t h10 h8 h7 h1 _x41 _x42 _x35
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c350 h _x6 _x3 _x8 t h3 h16
  have h18 : ¬ p false 3 5 := fun t => c278 h _x6 _x1 _x8 t h3 h16
  exact c1212 h _x7 h9 h17 h5 h4 h11 h18 h6
theorem c3792 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h1 : ¬ p true 0 4 := fun t => c233 h t _x24 _x29 _x32 _x36 _x34
  have h2 : ¬ p true 0 6 := fun t => c227 h t _x24 _x29 _x28 _x34 _x41
  exact c1100 h _x22 h0 h1 h2 _x31 _x35 _x38 _x42
theorem c3793 (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3792 h t _x22 _x31 _x38 _x36 _x34 _x29 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3178 h t _x22 h0 _x42 _x33 _x38 _x32 _x31 _x34 _x35 _x29)
  have h2 : ¬ p true 0 4 := fun t => c219 h t h1 _x36 _x32 _x29 _x37
  have h3 : ¬ p true 0 6 := fun t => c215 h t h1 _x34 _x37 _x29 _x32
  exact c1095 h _x22 h0 h2 h3 _x31 _x35 _x38 _x42
theorem c3794 (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3793 h t _x31 _x38 _x37 _x36 _x33 _x34 _x29 _x32 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c181 h t h0 _x32 _x36 _x34 _x37
  have h2 : ¬ p true 0 6 := fun t => c159 h t h0 _x29 _x37 _x34 _x36
  have h3 : ¬ p true 0 2 := fun t => c161 h t h0 _x29 _x37 _x41 _x36
  have h4 : ¬ p true 0 4 := fun t => c179 h t h0 _x32 _x36 _x33 _x37
  exact c1090 h h3 h1 h4 h2 _x31 _x35 _x38 _x42
theorem c3795 (_x40 : p true 4 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 _x40 t
  have h1 : ¬ p true 1 5 := fun t => c819 h t _x29 _x39 _x36 _x34 _x40
  exact c3794 h h1 h0 _x28 _x37 _x36 _x33 _x34 _x29 _x32 _x41 _x42 _x35
theorem c3796 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h1 : ¬ p true 0 4 := fun t => c233 h t _x24 _x29 _x32 _x36 _x34
  have h2 : ¬ p true 0 6 := fun t => c227 h t _x24 _x29 _x28 _x34 _x41
  exact c1099 h _x22 h0 h1 h2 _x31 _x35 _x40 _x42
theorem c3797 (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1109 h _x22 _x23 _x24 t _x31 _x35 _x40 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1104 h _x22 _x23 _x24 t _x31 _x35 _x40 _x42)
  exact c257 h h1 h0 _x34 _x33 _x29 _x32
theorem c3798 (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3796 h t _x22 _x31 _x40 _x36 _x34 _x29 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3797 h t h0 _x22 _x31 _x40 _x33 _x34 _x29 _x32 _x42 _x35)
  have h2 : ¬ p true 0 4 := fun t => c219 h t h1 _x36 _x32 _x29 _x37
  have h3 : ¬ p true 0 6 := fun t => c215 h t h1 _x34 _x37 _x29 _x32
  exact c1094 h _x22 h0 h2 h3 _x31 _x35 _x40 _x42
theorem c3799 (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3798 h t _x31 _x40 _x37 _x36 _x33 _x34 _x29 _x32 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c181 h t h0 _x32 _x36 _x34 _x37
  have h2 : ¬ p true 0 6 := fun t => c159 h t h0 _x29 _x37 _x34 _x36
  have h3 : ¬ p true 0 2 := fun t => c161 h t h0 _x29 _x37 _x41 _x36
  have h4 : ¬ p true 0 4 := fun t => c179 h t h0 _x32 _x36 _x33 _x37
  exact c1089 h h3 h1 h4 h2 _x31 _x35 _x40 _x42
theorem c3800 (_x24 : p true 0 3) (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h1 : ¬ p true 0 4 := fun t => c233 h t _x24 _x29 _x32 _x36 _x34
  have h2 : ¬ p true 0 6 := fun t => c227 h t _x24 _x29 _x28 _x34 _x41
  exact c1097 h _x22 h0 h1 h2 _x35 _x38 _x40 _x42
theorem c3801 (_x22 : ¬ p true 0 1) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3800 h t _x22 _x38 _x40 _x36 _x34 _x29 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c3210 h _x22 t h0 _x42 _x38 _x34 _x37 _x32 _x40 _x35 _x29)
  have h2 : ¬ p true 0 2 := fun t => c219 h h1 t _x36 _x32 _x29 _x37
  have h3 : ¬ p true 0 6 := fun t => c257 h t h1 _x34 _x33 _x29 _x32
  exact c1102 h _x22 h2 h0 h3 _x35 _x38 _x40 _x42
theorem c3802 (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3801 h t _x38 _x40 _x37 _x36 _x33 _x34 _x29 _x32 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c181 h t h0 _x32 _x36 _x34 _x37
  have h2 : ¬ p true 0 6 := fun t => c159 h t h0 _x29 _x37 _x34 _x36
  have h3 : ¬ p true 0 2 := fun t => c161 h t h0 _x29 _x37 _x41 _x36
  have h4 : ¬ p true 0 4 := fun t => c179 h t h0 _x32 _x36 _x33 _x37
  exact c1087 h h3 h1 h4 h2 _x35 _x38 _x40 _x42
theorem c3803 (_x37 : p true 3 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 4 5 := fun t => c3795 h t _x37 _x36 _x39 _x33 _x34 _x29 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c3799 h t h0 _x28 _x37 _x36 _x33 _x34 _x29 _x32 _x41 _x42 _x35)
  have h2 : ¬ p true 3 5 := fun t => c763 h h1 _x28 _x34 _x41 _x39 t
  exact c3802 h h2 h0 _x28 _x37 _x36 _x33 _x34 _x29 _x32 _x41 _x42 _x35
theorem c3804 (_x16 : p false 3 4) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 _x14 t _x9 _x16
  have h1 : ¬ p false 3 5 := fun t => c52 h _x2 _x1 _x9 _x16 t _x14
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  exact c763 h h2 _x28 _x34 _x41 _x39 h3
theorem c3805 (_x39 : p true 3 6) (_x33 : p true 2 3) (_x9 : p false 1 4) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 2 4 := fun t => c394 h _x6 _x1 _x9 t h0 h1
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c404 h _x2 _x1 _x9 t h1 h0
  have h5 : ¬ p false 1 6 := fun t => c456 h _x4 _x2 h0 h1 t _x9
  have h6 : ¬ p false 1 3 := fun t => c3791 h t _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c3773 h t _x41 _x42 _x35 h8 _x4 _x3 _x2 _x1)
  have h10 : ¬ p false 3 4 := fun t => c3804 h t _x39 h3 _x9 _x41 h0 h8 _x3 _x2 _x1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c3803 h h11 t h8 _x39 _x33 h3 h7 h9 _x41 _x42 _x35
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c470 h _x6 _x4 _x9 t h0 h13
  have h15 : ¬ p false 4 5 := fun t => c398 h _x6 _x1 _x9 t h0 h13
  exact c1262 h _x7 h6 h14 h5 h2 h10 h15 h4
theorem c3806 (_x18 : p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : p false 1 4) (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 6 := fun t => c404 h _x2 _x1 _x9 t _x21 _x14
  have h1 : ¬ p false 1 6 := fun t => c456 h _x4 _x2 _x14 _x21 t _x9
  have h2 : ¬ p false 3 4 := fun t => c654 h _x4 _x2 _x14 _x21 _x18 t
  have h3 : ¬ p false 1 5 := fun t => c584 h _x4 _x3 _x18 _x21 t _x9
  have h4 : ¬ p false 4 5 := fun t => c520 h _x3 _x1 _x9 t _x21 _x18
  exact c1262 h _x7 _x8 h3 h1 _x13 h2 h4 h0
theorem c3807 (_x9 : p false 1 4) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c3791 h t _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 4 := fun t => c394 h _x6 _x1 _x9 t h2 h1
  have h5 : ¬ p false 1 6 := fun t => c456 h _x4 _x2 h2 h1 t _x9
  have h6 : ¬ p false 4 6 := fun t => c404 h _x2 _x1 _x9 t h1 h2
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h8 : ¬ p false 3 6 := fun t => c3806 h t h4 _x9 h0 h1 h2 _x7 _x4 _x3 _x2 _x1
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c3804 h t h9 h7 _x9 _x41 h2 h3 _x3 _x2 _x1
  have h11 : ¬ p true 2 3 := fun t => c3805 h h9 t _x9 _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c120 h _x4 _x3 h12 h2 t _x9
  have h14 : ¬ p false 4 5 := fun t => c54 h _x3 _x1 _x9 t h2 h12
  exact c1262 h _x7 h0 h13 h5 h4 h10 h14 h6
theorem c3808 (_x38 : p true 3 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c747 h _x32 _x28 _x33 _x38 t _x41
  have h1 : ¬ p true 1 5 := fun t => c855 h _x32 t _x38 _x33 _x34 _x41
  have h2 : ¬ p true 0 3 := fun t => c3201 h t _x42 h1 _x30 _x33 _x34 _x32 h0 _x36 _x41 _x35 _x29
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c3762 h t h1 _x28 h0 _x36 _x39 _x33 _x29 _x34 _x30 _x41 _x42 _x35)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c3203 h t h2 _x42 h1 _x30 _x33 _x39 _x34 h0 _x41 _x35 _x29)
  exact c183 h h4 h3 _x32 _x39 _x33 _x34
theorem c3809 (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x42 : ¬ p true 5 6) (_x33 : p true 2 3) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3179 h t _x24 _x42 _x33 _x38 _x32 _x31 _x39 _x30 _x34 _x41 _x35 _x29)
  have h1 : ¬ p true 0 6 := fun t => c155 h t h0 _x29 _x33 _x34 _x41
  have h2 : ¬ p true 0 4 := fun t => c183 h t h0 _x32 _x39 _x33 _x34
  have h3 : ¬ p true 0 2 := fun t => c177 h t h0 _x30 _x41 _x39 _x33
  exact c1090 h h3 _x24 h2 h1 _x31 _x35 _x38 _x42
theorem c3810 (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3177 h t _x42 _x33 _x38 _x32 _x31 _x30 _x34 _x36 _x41 _x35 _x29
  exact c3809 h h0 _x31 _x42 _x33 _x38 _x32 _x29 _x39 _x30 _x34 _x41 _x35
theorem c3811 (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c3808 h t _x36 _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c3810 h t h0 _x36 _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35)
  have h2 : ¬ p true 4 5 := fun t => c751 h h1 _x28 _x33 _x39 _x41 t
  have h3 : ¬ p true 0 3 := fun t => c3209 h t _x42 h0 _x30 _x33 _x34 _x32 h2 _x36 _x41 _x35 _x29
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c3765 h t _x22 h0 h2 _x36 _x39 _x33 _x29 _x34 _x30 _x42 _x35 _x28)
  have h5 : ¬ p true 0 6 := fun t => c203 h t h4 _x33 _x29 _x30 _x41
  have h6 : ¬ p true 0 4 := fun t => c209 h t h4 _x33 _x39 _x32 _x30
  exact c1092 h _x22 h3 h6 h5 _x35 h0 h2 _x42
theorem c3812 (_x36 : p true 2 6) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 3 5 := fun t => c3808 h t _x36 _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c3810 h t h0 _x36 _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35)
  have h2 : ¬ p true 4 5 := fun t => c751 h h1 _x28 _x33 _x39 _x41 t
  have h3 : ¬ p true 0 3 := fun t => c3209 h t _x42 h0 _x30 _x33 _x34 _x32 h2 _x36 _x41 _x35 _x29
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c3811 h t _x36 _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28)
  have h5 : ¬ p true 0 6 := fun t => c155 h t h4 _x29 _x33 _x34 _x41
  have h6 : ¬ p true 0 4 := fun t => c183 h t h4 _x32 _x39 _x33 _x34
  have h7 : ¬ p true 0 2 := fun t => c177 h t h4 _x30 _x41 _x39 _x33
  exact c1087 h h7 h3 h6 h5 _x35 h0 h2 _x42
theorem c3813 (_x24 : p true 0 3) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c855 h _x32 t _x38 _x33 _x34 _x41
  have h1 : ¬ p true 4 5 := fun t => c747 h _x32 _x28 _x33 _x38 t _x41
  have h2 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h3 : ¬ p true 0 1 := fun t => c187 h _x24 t _x32 _x41 _x34 _x33
  have h4 : ¬ p true 0 6 := fun t => c239 h t _x24 _x33 _x34 _x30 _x32
  have h5 : ¬ p true 0 4 := fun t => c247 h t _x24 _x39 _x32 _x28 _x34
  exact c1099 h h3 h2 h5 h4 h0 _x35 h1 _x42
theorem c3814 (_x38 : p true 3 5) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c747 h _x32 _x28 _x33 _x38 t _x41
  have h1 : ¬ p true 1 5 := fun t => c855 h _x32 t _x38 _x33 _x34 _x41
  have h2 : ¬ p true 0 3 := fun t => c3813 h t _x38 _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c3203 h t h2 _x42 h1 _x30 _x33 _x39 _x34 h0 _x41 _x35 _x29)
  have h4 : ¬ p true 0 1 := fun t => c183 h h3 t _x32 _x39 _x33 _x34
  have h5 : ¬ p true 0 2 := fun t => c205 h h3 t _x33 _x29 _x32 _x41
  exact c3776 h h5 h2 h4 h1 h0 _x30 _x39 _x33 _x42 _x35 _x28
theorem c3815 (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c3814 h t _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3809 h t _x31 _x42 _x33 h0 _x32 _x29 _x39 _x30 _x34 _x41 _x35)
  have h2 : ¬ p true 0 2 := fun t => c217 h h1 t _x34 _x41 _x32 _x29
  have h3 : ¬ p true 0 1 := fun t => c187 h h1 t _x32 _x41 _x34 _x33
  have h4 : ¬ p true 0 6 := fun t => c239 h t h1 _x33 _x34 _x30 _x32
  have h5 : ¬ p true 0 4 := fun t => c247 h t h1 _x39 _x32 _x28 _x34
  exact c1100 h h3 h2 h5 h4 _x31 _x35 h0 _x42
theorem c3816 (_x24 : p true 0 3) (_x39 : p true 3 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c3815 h t _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 4 5 := fun t => c751 h h0 _x28 _x33 _x39 _x41 t
  have h2 : ¬ p true 3 5 := fun t => c3814 h t _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h3 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h4 : ¬ p true 0 1 := fun t => c187 h _x24 t _x32 _x41 _x34 _x33
  have h5 : ¬ p true 0 6 := fun t => c239 h t _x24 _x33 _x34 _x30 _x32
  have h6 : ¬ p true 0 4 := fun t => c247 h t _x24 _x39 _x32 _x28 _x34
  exact c1097 h h4 h3 h6 h5 _x35 h2 h1 _x42
theorem c3817 (_x39 : p true 3 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 2 6 := fun t => c3812 h t _x39 _x28 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p true 3 5 := fun t => c3814 h t _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c718 h _x6 _x4 t h4 h0 h2
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c3815 h t _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28)
  have h8 : ¬ p true 4 5 := fun t => c751 h h7 _x28 _x33 _x39 _x41 t
  have h9 : ¬ p true 0 3 := fun t => c3816 h t _x39 _x34 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c3211 h t h9 _x42 h3 _x30 _x33 _x39 _x34 h6 _x32 h8 _x41 _x35 _x29)
  have h11 : ¬ p true 0 1 := fun t => c183 h h10 t _x32 _x39 _x33 _x34
  have h12 : ¬ p true 0 2 := fun t => c205 h h10 t _x33 _x29 _x32 _x41
  exact c3785 h h12 h9 h11 h8 h3 _x30 _x39 _x33 _x42 _x35 _x28
theorem c3818 (_x38 : p true 3 5) (_x37 : p true 3 4) (_x18 : p false 3 6) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 4 5 := fun t => c747 h _x32 _x28 _x33 _x38 t _x41
  have h2 : ¬ p true 1 5 := fun t => c855 h _x32 t _x38 _x33 _x34 _x41
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h4 : ¬ p true 2 6 := fun t => c3799 h h2 h1 _x28 _x37 t _x33 _x34 _x29 _x32 _x41 _x42 _x35
  have h5 : ¬ p false 2 6 := fun t => c700 h _x4 _x3 _x18 t h0 h3
  exact c15 h h5 h4
theorem c3819 (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x35 : ¬ p true 2 5) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c3794 h t _x38 _x28 _x37 _x36 _x33 _x34 _x29 _x32 _x41 _x42 _x35)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c3802 h _x38 t _x28 _x37 _x36 _x33 _x34 _x29 _x32 _x41 _x42 _x35)
  exact c861 h _x32 h0 h1 _x37 _x33 _x36
theorem c3820 (_x34 : p true 2 4) (_x33 : p true 2 3) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c3807 h t _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p false 1 3 := fun t => c3791 h t _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c3773 h t _x41 _x42 _x35 h4 _x4 _x3 _x2 _x1)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : ¬ p true 3 6 := fun t => c3817 h t _x34 _x33 h1 h3 h5 _x41 _x42 _x35 h4 _x6 _x4
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c654 h _x4 _x2 h7 h6 h9 t
  have h11 : ¬ p false 2 4 := fun t => c704 h _x4 _x3 h9 h6 h7 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h13 : ¬ p true 3 5 := fun t => c3818 h t h12 h9 _x34 _x33 h3 h5 _x41 _x42 _x35 h4 _x4 _x3
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h9 h14 h7
  have h16 : ¬ p false 4 6 := fun t => c648 h _x4 _x2 h7 h14 h9 t
  have h17 : ¬ p true 2 6 := fun t => c3819 h t h13 h4 _x35 h12 _x33 _x34 h3 h5 _x41 _x42
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c700 h _x4 _x3 h9 h18 h7 t
  have h20 : ¬ p false 1 5 := fun t => c288 h _x3 _x1 t h7 h18 h9
  exact c1262 h _x7 h2 h20 h15 h11 h10 h19 h16
theorem c3821 (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c225 h _x24 t _x36 _x41 _x30 _x29
  have h1 : ¬ p true 0 1 := fun t => c175 h _x24 t _x30 _x41 _x36 _x33
  have h2 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  have h3 : ¬ p true 0 6 := fun t => c235 h t _x24 _x33 _x28 _x30 _x41
  exact c1099 h h1 h0 h2 h3 _x31 _x35 _x40 _x42
theorem c3822 (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3821 h t _x31 _x36 _x40 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c3202 h _x22 t h0 _x42 _x31 _x30 _x33 _x40 _x41 _x35 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c3776 h t h0 _x22 _x31 _x40 _x30 _x39 _x33 _x42 _x35 _x28)
  exact c219 h h1 h2 _x36 _x32 _x29 _x37
theorem c3823 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c747 h _x32 _x28 _x33 _x38 t _x41
  have h1 : ¬ p true 1 5 := fun t => c847 h t _x30 _x41 _x36 _x33 _x38
  have h2 : ¬ p true 0 3 := fun t => c3821 h t h1 _x36 h0 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c3822 h t h1 _x36 h0 _x37 _x39 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28)
  have h4 : ¬ p true 0 2 := fun t => c161 h t h3 _x29 _x37 _x41 _x36
  have h5 : ¬ p true 0 6 := fun t => c143 h t h3 _x28 _x33 _x37 _x41
  have h6 : ¬ p true 0 4 := fun t => c179 h t h3 _x32 _x36 _x33 _x37
  exact c1089 h h4 h2 h6 h5 h1 _x35 h0 _x42
theorem c3824 (_x38 : p true 3 5) (_x13 : p false 2 4) (_x33 : p true 2 3) (_x9 : ¬ p false 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 3 4 := fun t => c682 h _x6 _x3 t _x13 h1 h0
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c704 h _x4 _x3 t h0 h1 _x13
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 1 6 := fun t => c426 h _x4 _x1 t h0 h1 _x13
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 4 5 := fun t => c747 h _x32 h8 _x33 _x38 t _x41
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c670 h _x6 _x3 t _x13 h10 h0
  have h12 : ¬ p true 2 6 := fun t => c3823 h t _x38 h3 h5 _x33 h7 _x29 _x32 _x41 _x42 _x35 h8
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c414 h _x4 _x1 t h0 h13 _x13
  have h15 : ¬ p false 3 5 := fun t => c696 h _x4 _x3 t h0 h13 _x13
  exact c1212 h _x7 _x9 h14 h6 h11 h2 h15 h4
theorem c3825 (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c225 h _x24 t _x36 _x41 _x30 _x29
  have h1 : ¬ p true 0 1 := fun t => c175 h _x24 t _x30 _x41 _x36 _x33
  have h2 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  have h3 : ¬ p true 0 6 := fun t => c235 h t _x24 _x33 _x28 _x30 _x41
  exact c1100 h h1 h0 h2 h3 _x31 _x35 _x38 _x42
theorem c3826 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3781 h t _x24 _x22 _x31 _x38 _x37 _x33 _x32 _x42 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c203 h t h0 _x33 _x29 _x30 _x41
  have h2 : ¬ p true 0 4 := fun t => c209 h t h0 _x33 _x39 _x32 _x30
  exact c1095 h _x22 _x24 h2 h1 _x31 _x35 _x38 _x42
theorem c3827 (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3825 h t _x31 _x36 _x38 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c3826 h t h0 _x31 _x38 _x37 _x39 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28)
  have h2 : ¬ p true 0 2 := fun t => c161 h t h1 _x29 _x37 _x41 _x36
  have h3 : ¬ p true 0 6 := fun t => c143 h t h1 _x28 _x33 _x37 _x41
  have h4 : ¬ p true 0 4 := fun t => c179 h t h1 _x32 _x36 _x33 _x37
  exact c1090 h h2 h0 h4 h3 _x31 _x35 _x38 _x42
theorem c3828 (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c225 h _x24 t _x36 _x41 _x30 _x29
  have h1 : ¬ p true 0 1 := fun t => c175 h _x24 t _x30 _x41 _x36 _x33
  have h2 : ¬ p true 0 4 := fun t => c241 h t _x24 _x33 _x36 _x32 _x30
  have h3 : ¬ p true 0 6 := fun t => c235 h t _x24 _x33 _x28 _x30 _x41
  exact c1097 h h1 h0 h2 h3 _x35 _x38 _x40 _x42
theorem c3829 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3785 h t _x24 _x22 _x40 _x38 _x30 _x39 _x33 _x42 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c203 h t h0 _x33 _x29 _x30 _x41
  have h2 : ¬ p true 0 4 := fun t => c209 h t h0 _x33 _x39 _x32 _x30
  exact c1092 h _x22 _x24 h2 h1 _x35 _x38 _x40 _x42
theorem c3830 (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c3827 h t _x36 _x38 _x37 _x39 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28)
  have h1 : ¬ p true 4 5 := fun t => c751 h h0 _x28 _x33 _x39 _x41 t
  have h2 : ¬ p true 0 3 := fun t => c3828 h t h1 _x36 _x38 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c3829 h t h2 h1 _x38 _x39 _x33 _x30 _x29 _x32 _x41 _x42 _x35 _x28)
  have h4 : ¬ p true 0 2 := fun t => c161 h t h3 _x29 _x37 _x41 _x36
  have h5 : ¬ p true 0 6 := fun t => c143 h t h3 _x28 _x33 _x37 _x41
  have h6 : ¬ p true 0 4 := fun t => c179 h t h3 _x32 _x36 _x33 _x37
  exact c1087 h h4 h2 h6 h5 _x35 _x38 h1 _x42
theorem c3831 (_x33 : p true 2 3) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c3807 h t _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p false 1 3 := fun t => c3791 h t _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c3773 h t _x41 _x42 _x35 h4 _x4 _x3 _x2 _x1)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h8 : ¬ p true 2 4 := fun t => c3820 h t _x33 _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c704 h _x4 _x3 t h6 h7 h9
  have h11 : ¬ p false 3 4 := fun t => c682 h _x6 _x3 t h9 h7 h6
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : ¬ p true 3 5 := fun t => c3824 h t h9 _x33 h0 h3 h5 _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x1
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 h15 h6 t h9
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  exact c3830 h h17 h14 h4 h13 h12 _x33 h1 h3 h5 _x41 _x42 _x35
theorem c3832 (_x24 : p true 0 3) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h1 : ¬ p true 0 1 := fun t => c181 h _x24 t _x32 _x36 _x34 _x37
  exact c3760 h _x24 h0 h1 _x31 _x40 _x36 _x39 _x29 _x34 _x30 _x42 _x35 _x28
theorem c3833 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1109 h _x22 _x23 _x24 t _x31 _x35 _x40 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1104 h _x22 _x23 _x24 t _x31 _x35 _x40 _x42)
  exact c255 h h1 h0 _x34 _x28 _x29 _x39
theorem c3834 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3833 h t _x22 _x24 _x34 _x40 _x31 _x39 _x29 _x42 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c219 h t h0 _x36 _x32 _x29 _x37
  have h2 : ¬ p true 0 6 := fun t => c195 h t h0 _x28 _x30 _x37 _x39
  exact c1094 h _x22 _x24 h1 h2 _x31 _x35 _x40 _x42
theorem c3835 (_x34 : p true 2 4) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3832 h t _x34 _x40 _x31 _x36 _x39 _x37 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c3834 h t h0 _x34 _x40 _x31 _x36 _x39 _x37 _x30 _x29 _x32 _x42 _x35 _x28)
  have h2 : ¬ p true 0 6 := fun t => c159 h t h1 _x29 _x37 _x34 _x36
  have h3 : ¬ p true 0 2 := fun t => c161 h t h1 _x29 _x37 _x41 _x36
  have h4 : ¬ p true 0 4 := fun t => c163 h t h1 _x29 _x39 _x36 _x34
  exact c1089 h h3 h0 h4 h2 _x31 _x35 _x40 _x42
theorem c3836 (_x36 : p true 2 6) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x37 : p true 3 4) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 1 5 := fun t => c783 h t _x28 _x36 _x41 _x37 _x38
  have h2 : ¬ p true 4 5 := fun t => c781 h _x30 _x28 _x36 _x39 _x38 t
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c670 h _x6 _x3 _x12 t h3 h0
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  exact c3835 h h5 h2 _x28 h1 _x36 _x39 _x37 _x30 _x29 _x32 _x41 _x42 _x35
theorem c3837 (_x39 : p true 3 6) (_x38 : p true 3 5) (_x12 : p false 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 3 4 := fun t => c714 h _x6 _x4 t _x12 h0 h1
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c3836 h t _x39 _x38 h3 _x12 _x30 _x29 _x32 _x41 _x42 _x35 _x28 _x6 _x3
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 4 5 := fun t => c680 h _x4 _x3 _x12 h5 h1 t
  have h7 : ¬ p false 1 5 := fun t => c294 h _x3 _x1 t h1 h5 _x12
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h10 : ¬ p true 2 4 := fun t => c759 h _x32 _x28 t h8 _x38 _x39
  exact c3247 h _x38 _x32 _x29 _x39 h3 h9 h10 _x30 h8 h4 _x41 _x35
theorem c3838 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c714 h _x6 _x4 t _x12 _x14 _x21
  have h1 : ¬ p false 4 6 := fun t => c676 h _x4 _x3 _x12 _x14 _x21 t
  have h2 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t _x21 _x14 _x12
  have h3 : ¬ p false 2 4 := fun t => c704 h _x4 _x3 _x18 _x21 _x14 t
  have h4 : ¬ p false 4 5 := fun t => c722 h _x6 _x4 t _x14 _x12 _x18
  have h5 : ¬ p false 1 5 := fun t => c286 h _x6 _x1 t _x14 _x12 _x18
  exact c1262 h _x7 _x8 h5 h2 h3 h0 h4 h1
theorem c3839 (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c217 h _x24 t _x34 _x41 _x32 _x29
  have h1 : ¬ p true 0 1 := fun t => c181 h _x24 t _x32 _x36 _x34 _x37
  exact c3756 h _x24 h0 h1 _x31 _x38 _x36 _x39 _x29 _x34 _x30 _x42 _x35 _x28
theorem c3840 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1105 h _x22 _x23 _x24 t _x31 _x35 _x38 _x42)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1110 h _x22 _x23 _x24 t _x31 _x35 _x38 _x42)
  exact c259 h h0 h1 _x37 _x29 _x28 _x36
theorem c3841 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3840 h t _x22 _x24 _x31 _x36 _x38 _x37 _x29 _x42 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c219 h t h0 _x36 _x32 _x29 _x37
  have h2 : ¬ p true 0 6 := fun t => c195 h t h0 _x28 _x30 _x37 _x39
  exact c1095 h _x22 _x24 h1 h2 _x31 _x35 _x38 _x42
theorem c3842 (_x31 : ¬ p true 1 5) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3839 h t _x31 _x36 _x34 _x38 _x39 _x37 _x30 _x29 _x32 _x41 _x42 _x35 _x28
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c3841 h t h0 _x31 _x36 _x38 _x39 _x37 _x30 _x29 _x32 _x42 _x35 _x28)
  have h2 : ¬ p true 0 6 := fun t => c159 h t h1 _x29 _x37 _x34 _x36
  have h3 : ¬ p true 0 2 := fun t => c161 h t h1 _x29 _x37 _x41 _x36
  have h4 : ¬ p true 0 4 := fun t => c163 h t h1 _x29 _x39 _x36 _x34
  exact c1090 h h3 h0 h4 h2 _x31 _x35 _x38 _x42
theorem c3843 (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c181 h _x24 t _x32 _x36 _x34 _x37
  exact c3800 h _x24 h0 _x38 _x40 _x36 _x34 _x29 _x32 _x41 _x42 _x35 _x28
theorem c3844 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3210 h _x22 t _x24 _x42 _x38 _x34 _x37 _x32 _x40 _x35 _x29)
  have h1 : ¬ p true 0 2 := fun t => c219 h h0 t _x36 _x32 _x29 _x37
  have h2 : ¬ p true 0 6 := fun t => c255 h t h0 _x34 _x28 _x29 _x39
  exact c1102 h _x22 h1 _x24 h2 _x35 _x38 _x40 _x42
theorem c3845 (_x36 : p true 2 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c3842 h t _x36 _x28 _x34 _x38 _x39 _x37 _x30 _x29 _x32 _x41 _x42 _x35)
  have h1 : ¬ p true 4 5 := fun t => c779 h h0 _x28 _x36 _x39 _x37 t
  have h2 : ¬ p true 0 3 := fun t => c3843 h t h1 _x36 _x34 _x38 _x37 _x29 _x32 _x41 _x42 _x35 _x28
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c3844 h t h2 h1 _x36 _x34 _x38 _x39 _x37 _x29 _x32 _x42 _x35 _x28)
  have h4 : ¬ p true 0 6 := fun t => c159 h t h3 _x29 _x37 _x34 _x36
  have h5 : ¬ p true 0 2 := fun t => c161 h t h3 _x29 _x37 _x41 _x36
  have h6 : ¬ p true 0 4 := fun t => c163 h t h3 _x29 _x39 _x36 _x34
  exact c1087 h h5 h2 h6 h4 _x35 _x38 h1 _x42
theorem c3846 (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c3773 h t _x41 _x42 _x35 h2 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 3 := fun t => c3791 h t _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c3807 h t _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c3831 h t _x41 _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t h0 h1 h9
  have h11 : ¬ p false 4 6 := fun t => c676 h _x4 _x3 h9 h1 h0 t
  have h12 : ¬ p false 3 4 := fun t => c714 h _x6 _x4 t h9 h1 h0
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p false 3 6 := fun t => c3838 h t h9 h4 h0 h1 _x7 _x6 _x4 _x3 _x1
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c3837 h h15 t h9 h7 h5 h3 _x41 _x42 _x35 h2 _x6 _x4 _x3 _x1
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c706 h _x6 _x4 t h9 h17 h0
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c3845 h t h19 h2 _x35 h16 h15 h13 h7 h5 h3 _x41 _x42
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c680 h _x4 _x3 h9 h21 h0 t
  have h23 : ¬ p false 1 5 := fun t => c294 h _x3 _x1 t h0 h21 h9
  exact c1262 h _x7 h4 h23 h10 h18 h12 h22 h11
theorem c3847 (_x24 : p true 0 3) (_x38 : p true 3 5) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c67 h _x24 t _x31 _x40 _x34 _x33
  have h1 : ¬ p true 0 2 := fun t => c93 h _x24 t _x34 _x30 _x31 _x38
  have h2 : ¬ p true 0 5 := fun t => c119 h t _x24 _x33 _x34 _x30 _x31
  have h3 : ¬ p true 0 4 := fun t => c117 h t _x24 _x33 _x28 _x31 _x40
  exact c1149 h h0 h1 h3 h2 _x32 _x36 _x41 _x42
theorem c3848 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3156 h t _x24 _x22 _x42 _x33 _x32 _x31 _x40 _x36 _x41 _x29)
  have h1 : ¬ p true 0 2 := fun t => c83 h h0 t _x33 _x29 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c141 h h0 t _x37 _x33 _x28 _x31
  exact c1159 h _x22 h1 _x24 h2 _x32 _x36 _x41 _x42
theorem c3849 (_x36 : ¬ p true 2 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 3 5 := fun t => c300 h _x3 _x1 h0 h1 _x14 t
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 0 3 := fun t => c3847 h t h3 _x36 _x31 _x40 _x34 _x32 _x33 _x30 _x41 _x42 _x28
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c3848 h t h4 _x36 _x31 _x40 _x29 _x32 _x37 _x33 _x30 _x41 _x42 _x28)
  have h6 : ¬ p true 0 5 := fun t => c47 h t h5 _x30 _x34 _x33 h3
  have h7 : ¬ p true 0 4 := fun t => c25 h t h5 _x28 _x33 h3 _x40
  have h8 : ¬ p true 0 2 := fun t => c65 h t h5 _x31 h3 _x37 _x34
  exact c1139 h h8 h4 h7 h6 _x32 _x36 _x41 _x42
theorem c3850 (_x24 : p true 0 3) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c67 h _x24 t _x31 _x40 _x34 _x33
  have h1 : ¬ p true 0 2 := fun t => c93 h _x24 t _x34 _x30 _x31 _x38
  have h2 : ¬ p true 0 5 := fun t => c119 h t _x24 _x33 _x34 _x30 _x31
  have h3 : ¬ p true 0 4 := fun t => c117 h t _x24 _x33 _x28 _x31 _x40
  exact c1148 h h0 h1 h3 h2 _x32 _x39 _x41 _x42
theorem c3851 (_x22 : ¬ p true 0 1) (_x24 : ¬ p true 0 3) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3292 h t _x24 _x22 _x41 _x31 _x39 _x33 _x42 _x30 _x38 _x32)
  have h1 : ¬ p true 0 2 := fun t => c83 h h0 t _x33 _x29 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c141 h h0 t _x37 _x33 _x28 _x31
  exact c1158 h _x22 h1 _x24 h2 _x32 _x39 _x41 _x42
theorem c3852 (_x32 : ¬ p true 1 6) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 _x14 h0 h1 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p false 2 3 := fun t => c676 h _x4 _x3 t _x14 h0 h1
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t h1 h0 _x14
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h9 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 h8 h0 _x14 t
  have h10 : ¬ p false 1 3 := fun t => c336 h _x3 _x2 _x14 h0 h8 t
  have h11 : ¬ p false 4 5 := fun t => c424 h _x2 _x1 h8 h1 t _x14
  have h12 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 _x14 t h8 h1
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c3849 h t h16 h15 h14 h13 _x32 h3 h5 h7 _x41 _x42 _x14 _x28 _x3 _x1)
  have h18 : ¬ p true 3 6 := fun t => c779 h h16 _x28 h17 t h3 h15
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c648 h _x4 _x2 _x14 t h19 h1
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h22 : ¬ p true 0 3 := fun t => c3850 h t h21 h18 h16 h15 h13 _x32 h5 h7 _x41 _x42 _x28
  have h23 : p true 0 1 := Classical.byContradiction (fun t => c3851 h t h22 h21 h18 h16 h15 h14 _x32 h3 h5 h7 _x41 _x42 _x28)
  have h24 : ¬ p true 0 5 := fun t => c47 h t h23 h7 h13 h5 h21
  have h25 : ¬ p true 0 4 := fun t => c25 h t h23 _x28 h5 h21 h15
  have h26 : ¬ p true 0 2 := fun t => c65 h t h23 h16 h21 h3 h13
  exact c1138 h h26 h22 h25 h24 _x32 h18 _x41 _x42
theorem c3853 (_x8 : p false 1 3) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 _x14 _x21 _x20 t
  have h1 : ¬ p false 2 3 := fun t => c676 h _x4 _x3 t _x14 _x21 _x20
  have h2 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t _x20 _x21 _x14
  have h3 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 _x14 _x21 t _x8
  have h4 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 _x8 t _x21 _x14
  have h5 : ¬ p false 3 5 := fun t => c508 h _x4 _x1 _x8 t _x21 _x20
  have h6 : ¬ p false 1 5 := fun t => c556 h _x4 _x3 _x8 t _x21 _x20
  exact c1212 h _x7 h2 h6 h3 h1 h0 h5 h4
theorem c3854 (_x34 : p true 2 4) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 4 5 := fun t => c845 h _x32 _x30 t _x38 _x33 _x36
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c3778 h t h0 _x28 _x37 _x34 _x36 _x30 _x39 _x33 _x32 _x42 _x35)
  exact c857 h _x32 h1 _x38 _x37 _x34 _x36
theorem c3855 (_x36 : p true 2 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x12 : ¬ p false 2 3) (_x20 : p false 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 h1 h0 _x20 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t _x20 h0 h1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 4 5 := fun t => c845 h _x32 h6 t _x38 h4 _x36
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 h1 h9 _x20 t
  have h11 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t _x20 h9 h1
  have h12 : ¬ p true 2 4 := fun t => c3854 h t _x36 _x38 _x39 _x32 h3 h4 h6 _x42 _x35 h7
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t h0 _x20 h13
  have h15 : ¬ p false 3 5 := fun t => c644 h _x3 _x2 h13 _x20 h0 t
  exact c1212 h _x7 h5 h14 h11 _x12 h2 h15 h10
theorem c3856 (_x19 : p false 4 5) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c652 h _x3 _x2 _x14 _x19 _x20 t
  have h1 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t _x20 _x19 _x14
  exact c1212 h _x7 _x9 _x10 h1 _x12 _x16 _x17 h0
theorem c3857 (_x15 : p false 2 6) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 3 := fun t => c676 h _x4 _x3 t _x14 _x21 _x20
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 _x14 _x21 _x20 t
  have h3 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t _x20 _x21 _x14
  have h4 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t _x14 _x15 _x20
  have h5 : ¬ p false 3 5 := fun t => c692 h _x4 _x3 t _x14 _x15 _x20
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : ¬ p false 4 5 := fun t => c3856 h t h5 h4 h2 h0 h3 _x20 _x14 _x7 _x3 _x2 _x1
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c859 h _x32 h6 h8 t h1 _x39
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c426 h _x4 _x1 t _x21 _x14 h10
  have h12 : ¬ p false 3 6 := fun t => c704 h _x4 _x3 t _x21 _x14 h10
  exact c1212 h _x7 h3 h4 h11 h0 h2 h5 h12
theorem c3858 (_x39 : p true 3 6) (_x32 : p true 1 6) (_x20 : p false 4 6) (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 1 3 := fun t => c3853 h t _x20 h1 h0 _x7 _x4 _x3 _x2 _x1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 h0 h1 _x20 t
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 2 3 := fun t => c676 h _x4 _x3 t h0 h1 _x20
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t _x20 h1 h0
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 2 6 := fun t => c3857 h t _x39 _x32 _x20 h1 h0 _x7 _x4 _x3 _x2 _x1
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c3855 h h12 t _x39 _x32 h6 _x20 _x42 _x35 _x7 _x3 _x2 _x1
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c644 h _x3 _x2 t _x20 h1 h14
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c3783 h t h13 h10 h5 h16 h12 h9 _x39 h7 _x32 _x42 _x35)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c3787 h t h13 h10 h5 h16 h12 h9 _x39 h7 _x32 _x42 _x35)
  exact c819 h h17 h3 _x39 h12 h16 h18
theorem c3859 (_x24 : p true 0 3) (_x31 : p true 1 5) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 1 := fun t => c67 h _x24 t _x31 _x40 _x34 _x33
  have h1 : ¬ p true 0 2 := fun t => c93 h _x24 t _x34 _x30 _x31 _x38
  have h2 : ¬ p true 0 4 := fun t => c117 h t _x24 _x33 _x28 _x31 _x40
  exact c3672 h h2 h1 h0 _x37 _x39 _x31 _x34 _x41 _x42 _x36 _x28
theorem c3860 (_x42 : ¬ p true 5 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p true 4 6 := fun t => c3846 h t _x42 _x35 _x7 _x6 _x4 _x3 _x2 _x1
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t h4 h2 h0
  have h6 : ¬ p false 2 3 := fun t => c676 h _x4 _x3 t h0 h2 h4
  have h7 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 h0 h2 h4 t
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c3852 h t h3 _x42 h0 h1 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 1 3 := fun t => c3853 h t h4 h2 h0 _x7 _x4 _x3 _x2 _x1
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c3858 h t h11 h4 _x42 _x35 _x7 _x4 _x3 _x2 _x1
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 2 4 := fun t => c704 h _x4 _x3 h15 h2 h0 t
  have h17 : ¬ p false 3 5 := fun t => c648 h _x4 _x2 h0 t h15 h4
  have h18 : ¬ p false 4 5 := fun t => c652 h _x3 _x2 h0 t h4 h15
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h18 t)
  have h22 : ¬ p true 2 6 := fun t => c815 h h11 h13 h20 h21 h19 t
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h24 : ¬ p false 1 5 := fun t => c408 h _x4 _x1 t h0 h23 h4
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c10 h h24 t)
  have h26 : ¬ p true 0 3 := fun t => c3859 h t h25 h22 h21 h20 h19 h14 h10 h9 h8 h3 _x42 h1
  have h27 : p true 0 5 := Classical.byContradiction (fun t => c3172 h t h26 _x42 h14 h20 h19 h8 h9 h25 h21 h22 h3 h13)
  have h28 : ¬ p true 0 1 := fun t => c47 h h27 t h8 h19 h9 h20
  have h29 : ¬ p true 0 2 := fun t => c83 h h27 t h9 h13 h8 h21
  have h30 : ¬ p true 0 4 := fun t => c141 h h27 t h10 h9 h1 h25
  exact c3672 h h30 h29 h28 h10 h14 h25 h19 h3 _x42 h22 h1
theorem c3861 (_x21 : p false 5 6) (_x38 : p true 3 5) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c456 h _x4 _x2 _x14 _x21 _x11 t
  have h1 : ¬ p false 2 3 := fun t => c306 h _x3 _x1 _x11 _x21 _x14 t
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  exact c749 h h2 _x28 h3 _x38 _x42 _x41
theorem c3862 (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : ¬ p false 2 4 := fun t => c496 h _x6 _x5 _x14 t h0 _x11
  have h2 : ¬ p false 4 5 := fun t => c454 h _x6 _x2 _x14 t h0 _x11
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h1 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h5 : ¬ p false 3 4 := fun t => c3804 h t _x39 h3 h0 _x41 _x14 _x28 _x3 _x2 _x1
  have h6 : ¬ p true 3 4 := fun t => c2232 h _x30 t _x38 _x39 h4 _x41 _x42
  exact c16 h h5 h6
theorem c3863 (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x12 : p false 2 3) (_x21 : ¬ p false 5 6) (_x11 : p false 1 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c302 h _x5 _x1 _x11 t _x12 _x14
  have h1 : ¬ p false 1 3 := fun t => c376 h _x6 _x5 _x14 _x12 t _x11
  have h2 : ¬ p false 4 6 := fun t => c730 h _x6 _x5 _x14 _x12 _x16 t
  have h3 : ¬ p false 2 6 := fun t => c178 h _x4 _x1 _x11 t _x12 _x16
  have h4 : ¬ p false 1 4 := fun t => c50 h _x5 _x1 t _x16 _x12 _x14
  exact c1362 h _x7 h1 h4 _x10 h3 h0 h2 _x21
theorem c3864 (_x38 : p true 3 5) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h1 h0 _x6 _x4 _x3 _x2 _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h5 : ¬ p false 5 6 := fun t => c3861 h t _x38 _x11 _x41 h2 h3 h4 _x4 _x3 _x2 _x1
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c3862 h t _x38 _x39 _x11 _x41 h2 h3 h4 _x6 _x5 _x3 _x2 _x1)
  have h7 : ¬ p true 2 3 := fun t => c749 h h6 h4 t _x38 h2 _x41
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c358 h _x6 _x3 h8 h3 t _x11
  have h10 : ¬ p false 3 4 := fun t => c3863 h t h9 h8 h5 _x11 h3 h0 _x6 _x5 _x4 _x1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c787 h h6 h4 t h2 _x38 h11
  have h13 : ¬ p true 4 5 := fun t => c2332 h h11 _x38 h2 _x41 t _x39
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  exact c420 h _x4 _x1 _x11 h14 h3 h15
theorem c3865 (_x24 : p true 0 3) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c225 h _x24 t _x36 _x41 _x30 _x29
  have h1 : ¬ p true 0 1 := fun t => c175 h _x24 t _x30 _x41 _x36 _x33
  have h2 : ¬ p true 0 6 := fun t => c231 h t _x24 _x29 _x30 _x34 _x36
  have h3 : ¬ p true 0 4 := fun t => c249 h t _x24 _x39 _x36 _x28 _x30
  exact c1101 h h1 h0 h3 h2 _x31 _x35 _x38 _x40
theorem c3866 (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3865 h t _x40 _x31 _x33 _x34 _x30 _x36 _x29 _x38 _x39 _x41 _x35 _x28
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c3207 h t h0 _x38 _x31 _x30 _x33 _x39 _x34 _x40 _x41 _x35 _x29)
  have h2 : ¬ p true 0 1 := fun t => c163 h h1 t _x29 _x39 _x36 _x34
  have h3 : ¬ p true 0 2 := fun t => c223 h h1 t _x36 _x39 _x29 _x30
  have h4 : ¬ p true 0 6 := fun t => c253 h t h1 _x30 _x29 _x33 _x36
  exact c1106 h h2 h3 h0 h4 _x31 _x35 _x38 _x40
theorem c3867 (_x21 : p false 5 6) (_x29 : p true 1 3) (_x38 : ¬ p true 3 5) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p false 2 6 := fun t => c300 h _x3 _x1 _x11 t h0 h1
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : ¬ p false 1 4 := fun t => c456 h _x4 _x2 h0 _x21 _x11 t
  have h5 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 _x11 _x21 h0 t
  have h6 : ¬ p false 2 3 := fun t => c306 h _x3 _x1 _x11 _x21 h0 t
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : ¬ p true 1 5 := fun t => c793 h t _x29 h9 h8 _x41 _x42
  have h11 : ¬ p true 4 5 := fun t => c761 h _x29 _x28 h8 t _x42 _x39
  exact c3866 h h11 h10 _x28 h9 h8 h7 h3 _x29 _x38 _x39 _x41 _x35
theorem c3868 (_x9 : p false 1 4) (_x29 : p true 1 3) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 4 := fun t => c496 h _x6 _x5 _x14 t _x9 _x11
  have h1 : ¬ p false 4 5 := fun t => c454 h _x6 _x2 _x14 t _x9 _x11
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c13 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c761 h _x29 _x28 h2 h3 _x42 _x39
theorem c3869 (_x40 : p true 4 5) (_x21 : ¬ p false 5 6) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x39 : p true 3 6) (_x11 : p false 1 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 1 3 := fun t => c334 h _x6 _x2 _x14 _x17 t _x11
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p false 1 4 := fun t => c3868 h t h2 _x39 _x11 _x42 _x14 h0 _x6 _x5 _x2
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p true 3 4 := fun t => c789 h h2 h0 _x36 _x42 _x40 t
  have h6 : ¬ p true 2 3 := fun t => c801 h h4 h2 t _x36 _x42 _x40
  have h7 : ¬ p true 2 4 := fun t => c761 h h2 h0 t _x40 _x42 _x39
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c3863 h h8 t h9 _x21 _x11 _x14 _x7 _x6 _x5 _x4 _x1)
  exact c64 h _x2 _x1 h11 _x17 h8 h10
theorem c3870 (_x39 : p true 3 6) (_x11 : p false 1 6) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h1 h0 _x6 _x4 _x3 _x2 _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h5 : ¬ p true 3 5 := fun t => c3864 h t _x39 _x11 _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c334 h _x6 _x2 h3 h6 t _x11
  have h8 : ¬ p false 2 6 := fun t => c300 h _x3 _x1 _x11 t h3 h6
  have h9 : ¬ p false 3 6 := fun t => c304 h _x2 _x1 _x11 t h6 h3
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h12 : ¬ p false 5 6 := fun t => c3867 h t h10 h5 _x39 _x11 _x41 h2 h1 h4 _x4 _x3 _x2 _x1
  have h13 : ¬ p false 1 4 := fun t => c3868 h t h10 _x39 _x11 h2 h3 h4 _x6 _x5 _x2
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c3869 h t h12 h11 h6 _x39 _x11 h2 h3 h0 _x6 _x5 _x4 _x2 _x1
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 4 6 := fun t => c424 h _x2 _x1 _x11 t h16 h3
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c1362 h h0 h7 h13 t h8 h9 h17 h12)
  have h19 : ¬ p false 2 4 := fun t => c478 h _x6 _x4 t h3 h18 _x11
  have h20 : ¬ p false 2 3 := fun t => c358 h _x6 _x3 t h3 h18 _x11
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : ¬ p true 1 5 := fun t => c829 h t h14 h21 h22 _x39 h2
  exact c3866 h h15 h23 h4 h22 h21 h14 h11 h10 h5 _x39 _x41 h1
theorem c3871 (_x11 : p false 1 6) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h1 h0 _x6 _x4 _x3 _x2 _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h5 : ¬ p true 3 6 := fun t => c3870 h t _x11 _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c302 h _x5 _x1 _x11 h6 t h3
  have h8 : ¬ p false 3 5 := fun t => c304 h _x2 _x1 _x11 h6 t h3
  have h9 : ¬ p false 1 5 := fun t => c332 h _x3 _x2 h3 t _x11 h6
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h12 : ¬ p true 1 4 := fun t => c749 h t h4 h10 h11 h2 _x41
  have h13 : ¬ p false 5 6 := fun t => c3861 h t h11 _x11 _x41 h2 h3 h4 _x4 _x3 _x2 _x1
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : ¬ p false 2 4 := fun t => c496 h _x6 _x5 h3 t h14 _x11
  have h16 : ¬ p false 4 5 := fun t => c454 h _x6 _x2 h3 t h14 _x11
  have h17 : ¬ p false 2 6 := fun t => c472 h _x5 _x4 h14 _x11 t h3
  exact c1512 h h0 h7 h15 h17 h9 h8 h16 h13
theorem c3872 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c3804 h t _x39 _x34 _x9 _x41 _x14 _x28 _x3 _x2 _x1
  have h1 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 _x34 t _x38 _x42
  exact c16 h h0 h1
theorem c3873 (_x10 : p false 1 5) (_x19 : p false 4 5) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 6 := fun t => c398 h _x6 _x1 _x9 _x19 _x14 t
  have h1 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 _x19 _x14 t
  have h2 : ¬ p false 3 5 := fun t => c48 h _x3 _x1 _x9 _x13 _x14 t
  have h3 : ¬ p false 5 6 := fun t => c394 h _x6 _x1 _x9 _x13 _x14 t
  have h4 : ¬ p false 4 6 := fun t => c406 h _x6 _x1 _x10 _x14 _x13 t
  have h5 : ¬ p false 3 4 := fun t => c100 h _x3 _x2 _x14 _x10 _x9 t
  exact c1712 h _x8 h1 h5 h2 _x11 h0 h4 h3
theorem c3874 (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3530 h t _x40 _x30 _x31 _x39 _x37 _x33 _x29 _x42 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h2 : ¬ p true 0 2 := fun t => c281 h t h0 _x29 _x38 _x42 _x36
  have h3 : ¬ p true 0 3 := fun t => c295 h t h0 _x31 _x42 _x36 _x33
  have h4 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  exact c1041 h h2 h3 h1 h4 _x30 _x34 _x37 _x40
theorem c3875 (_x33 : p true 2 3) (_x8 : ¬ p false 1 3) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) (_x11 : ¬ p false 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p true 2 4 := fun t => c3872 h t _x39 h2 _x38 h1 _x41 _x42 _x14 _x28 _x3 _x2 _x1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c747 h h1 _x28 _x33 _x38 t _x41
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c398 h _x6 _x1 h2 h6 _x14 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : ¬ p false 1 5 := fun t => c3873 h t h6 _x8 h4 h2 _x11 _x14 _x6 _x3 _x2 _x1
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c745 h h10 _x28 _x33 t _x41 _x42
  exact c3874 h h10 h5 _x30 h3 _x28 h11 _x33 h0 _x42 _x38 _x39 h8
theorem c3876 (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) (_x11 : ¬ p false 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 2 4 := fun t => c3872 h t _x39 h0 _x38 h1 _x41 _x42 _x14 _x28 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t h0 h3 _x14
  have h5 : ¬ p true 2 3 := fun t => c3875 h t h4 _x39 _x30 _x38 _x11 _x41 _x42 _x14 _x28 _x6 _x3 _x2 _x1
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c50 h _x5 _x1 h0 t h6 _x14
  have h8 : ¬ p false 4 5 := fun t => c54 h _x3 _x1 h0 t _x14 h6
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  exact c2332 h h9 _x38 _x42 _x41 h10 _x39
theorem c3877 (_x8 : p false 1 3) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : ¬ p false 2 3 := fun t => c132 h _x5 _x4 _x9 _x8 t h1
  have h4 : ¬ p false 5 6 := fun t => c284 h _x2 _x1 _x8 _x18 t h1
  have h5 : ¬ p false 2 6 := fun t => c222 h _x4 _x2 t _x18 _x8 _x9
  have h6 : ¬ p false 2 4 := fun t => c110 h _x5 _x3 _x8 _x9 t h1
  have h7 : ¬ p false 3 5 := fun t => c102 h _x4 _x2 h1 t _x8 _x9
  have h8 : ¬ p false 4 5 := fun t => c104 h _x3 _x2 h1 t _x9 _x8
  have h9 : ¬ p false 1 5 := fun t => c330 h _x6 _x2 h1 t _x8 _x18
  exact c1512 h h2 h3 h6 h5 h9 h7 h8 h4
theorem c3878 (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c3871 h t _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h2 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h2 h1 _x6 _x4 _x3 _x2 _x1)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h7 : ¬ p true 3 6 := fun t => c3876 h t _x30 _x38 h0 _x41 h3 h4 h5 _x6 _x5 _x3 _x2 _x1
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c3877 h t h8 h6 _x6 _x5 _x4 _x3 _x2 _x1
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c765 h h10 h5 t _x41 h3 _x38
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c394 h _x6 _x1 h6 h12 h4 t
  have h14 : ¬ p false 3 5 := fun t => c48 h _x3 _x1 h6 h12 h4 t
  have h15 : ¬ p false 2 6 := fun t => c168 h _x3 _x1 h6 h12 t h8
  have h16 : ¬ p false 2 3 := fun t => c166 h _x6 _x1 h6 h12 t h8
  have h17 : ¬ p false 3 4 := fun t => c732 h _x6 _x5 h4 h12 t h8
  have h18 : ¬ p false 4 6 := fun t => c702 h _x5 _x3 h8 t h12 h4
  exact c1712 h h9 h16 h17 h14 h0 h15 h18 h13
theorem c3879 (_x9 : p false 1 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h2 h0 _x6 _x4 _x3 _x2 _x1)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c3878 h t _x38 _x41 _x6 _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 2 3 := fun t => c749 h h4 h1 t _x38 h3 _x41
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c3871 h t _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h10 : ¬ p false 1 5 := fun t => c120 h _x4 _x3 h6 h9 t _x9
  have h11 : ¬ p false 1 3 := fun t => c132 h _x5 _x4 _x9 t h6 h9
  have h12 : ¬ p false 3 4 := fun t => c50 h _x5 _x1 _x9 t h6 h9
  have h13 : ¬ p false 4 5 := fun t => c54 h _x3 _x1 _x9 t h9 h6
  have h14 : ¬ p true 2 4 := fun t => c3872 h t _x39 _x9 _x38 h8 _x41 h3 h9 h1 _x3 _x2 _x1
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c3247 h _x38 h8 h16 _x39 h17 h15 h14 h4 h18 t _x41 h2)
  exact c787 h h4 h1 h19 h3 _x38 h17
theorem c3880 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 3 := fun t => c749 h _x30 _x28 t _x38 _x42 _x41
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 1 3 := fun t => c765 h t _x28 _x34 _x41 _x42 _x38
  have h3 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 _x34 t _x38 _x42
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  exact c2341 h _x4 _x2 _x34 h4 _x14 h1 _x1 _x30 h5 _x38 _x39 _x41
theorem c3881 (_x8 : p false 1 3) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c38 h _x5 _x1 _x8 t _x13 _x14
  have h1 : ¬ p false 4 5 := fun t => c34 h _x5 _x1 _x8 _x12 _x13 t
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c2332 h h2 _x38 _x42 _x41 h3 _x39
theorem c3882 (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c749 h _x30 _x28 t _x38 _x42 _x41
  have h1 : ¬ p true 2 6 := fun t => c781 h _x30 _x28 t _x39 _x38 _x40
  have h2 : ¬ p true 0 6 := fun t => c2371 h _x30 t _x38 _x39 _x40 _x41 _x42
  have h3 : ¬ p true 0 5 := fun t => c2308 h t _x32 h0 _x35 _x34 h2 _x30 h1 _x38 _x39 _x40 _x41
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3246 h h2 t h0 _x38 _x32 _x39 _x34 _x30 _x40 h1 _x41 _x35)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c2309 h t h3 _x32 h0 _x35 _x34 h2 _x30 h1 _x38 _x42)
  exact c545 h h4 h5 _x32 _x41 _x40 _x38
theorem c3883 (_x39 : p true 3 6) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h2 h0 _x6 _x4 _x3 _x2 _x1)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c3878 h t _x38 _x41 _x6 _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 2 3 := fun t => c749 h h4 h1 t _x38 h3 _x41
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c3871 h t _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h10 : ¬ p false 1 4 := fun t => c3879 h t _x39 _x38 _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h11 : ¬ p true 2 4 := fun t => c3880 h t _x39 h4 _x38 h8 _x41 h3 h9 h1 _x4 _x2 _x1
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c3881 h t h12 _x39 h6 _x38 _x41 h3 h9 _x5 _x1
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c8 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c3882 h t h11 _x39 h4 _x38 h8 _x41 h3 h2 h1
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c670 h _x6 _x3 h6 h12 h16 t
  have h18 : ¬ p false 3 6 := fun t => c738 h _x6 _x5 h16 h12 h6 t
  have h19 : ¬ p false 4 6 := fun t => c674 h _x6 _x3 h6 h9 h16 t
  have h20 : ¬ p false 1 5 := fun t => c66 h _x3 _x1 t h16 h12 h6
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c1362 h h0 h13 h10 h20 t h18 h19 h17)
  have h23 : ¬ p false 3 4 := fun t => c740 h _x6 _x5 h16 t h6 h22
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h25 : ¬ p true 2 6 := fun t => c787 h h4 h1 t h3 _x38 h24
  exact c3268 h _x38 h11 h14 h2 h21 h4 h3 _x39 h24 h8 h25 _x41
theorem c3885 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3394 h t _x23 _x22 _x33 _x39 _x40 _x29 _x37 _x32 _x34 _x28)
  have h1 : ¬ p true 0 5 := fun t => c481 h t h0 _x34 _x36 _x32 _x31
  have h2 : ¬ p true 0 6 := fun t => c475 h t h0 _x34 _x28 _x31 _x42
  exact c1000 h _x22 _x23 h1 h2 _x29 _x33 _x37 _x39
theorem c3886 (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3885 h t _x22 _x36 _x37 _x29 _x34 _x31 _x40 _x39 _x33 _x32 _x42 _x28)
  have h1 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c465 h t h0 _x36 _x42 _x31 _x30
  have h3 : ¬ p true 0 6 := fun t => c431 h t h0 _x28 _x30 _x40 _x42
  exact c995 h _x22 h2 h1 h3 _x29 _x33 _x37 _x39
theorem c3887 (_x36 : p true 2 6) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3886 h t _x36 _x37 _x29 _x34 _x31 _x40 _x39 _x33 _x30 _x32 _x42 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 5 := fun t => c419 h t h0 _x32 _x36 _x34 _x40
  have h3 : ¬ p true 0 6 := fun t => c383 h t h0 _x28 _x34 _x40 _x42
  have h4 : ¬ p true 0 4 := fun t => c393 h t h0 _x28 _x36 _x42 _x40
  exact c990 h h1 h4 h2 h3 _x29 _x33 _x37 _x39
theorem c3888 (_x34 : p true 2 4) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 2 3 := fun t => c749 h _x30 _x28 t _x38 _x42 _x41
  have h2 : ¬ p true 1 3 := fun t => c765 h t _x28 _x34 _x41 _x42 _x38
  have h3 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 _x34 t _x38 _x42
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h5 : ¬ p false 2 6 := fun t => c282 h _x5 _x1 h4 h0 t _x14
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  exact c3887 h h6 h3 _x28 h2 _x34 _x31 _x40 _x39 h1 _x30 _x32 _x42
theorem c3889 (_x38 : p true 3 5) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c3871 h t _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h3 h2 _x6 _x4 _x3 _x2 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c3878 h t _x38 _x41 _x6 _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 2 3 := fun t => c749 h h7 h6 t _x38 h4 _x41
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p true 3 6 := fun t => c3883 h t _x38 _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c722 h _x6 _x4 t h5 h9 h11
  have h13 : ¬ p false 1 5 := fun t => c286 h _x6 _x1 t h5 h9 h11
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h16 : ¬ p true 2 4 := fun t => c3888 h t h15 h14 h10 h7 _x38 h1 _x41 h4 h5 h6 _x5 _x1
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c732 h _x6 _x5 h5 h17 t h11
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 2 6 := fun t => c787 h h7 h6 t h4 _x38 h19
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h22 : ¬ p false 1 3 := fun t => c282 h _x5 _x1 t h11 h21 h5
  have h23 : p true 1 3 := Classical.byContradiction (fun t => c8 h h22 t)
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c3257 h t h8 h23 h4 _x38 h1 h19 h16 h7 h14 h20 _x41 h3)
  have h25 : ¬ p true 0 1 := fun t => c503 h h24 t h23 h19 h14 h4
  have h26 : ¬ p true 0 5 := fun t => c611 h h24 t h15 h23 h19 _x41
  exact c2330 h h23 h3 h8 h16 h26 h25 h24 h7 h20 _x38 h14 h4
theorem c3890 (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1106 h _x22 _x23 t _x27 _x31 _x35 _x38 _x40)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1101 h _x22 _x23 t _x27 _x31 _x35 _x38 _x40)
  exact c233 h h1 h0 _x29 _x32 _x36 _x34
theorem c3891 (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3890 h t _x27 _x22 _x36 _x31 _x40 _x29 _x34 _x38 _x32 _x35)
  have h1 : ¬ p true 0 3 := fun t => c217 h t h0 _x34 _x41 _x32 _x29
  have h2 : ¬ p true 0 4 := fun t => c219 h t h0 _x36 _x32 _x29 _x37
  exact c1096 h _x22 h1 h2 _x27 _x31 _x35 _x38 _x40
theorem c3892 (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3891 h t _x22 _x36 _x31 _x40 _x37 _x29 _x34 _x38 _x32 _x41 _x35)
  have h1 : ¬ p true 0 4 := fun t => c259 h h0 t _x37 _x29 _x28 _x36
  have h2 : ¬ p true 0 2 := fun t => c215 h h0 t _x34 _x37 _x29 _x32
  have h3 : ¬ p true 0 3 := fun t => c245 h h0 t _x37 _x34 _x28 _x32
  exact c1111 h _x22 h2 h3 h1 _x31 _x35 _x38 _x40
theorem c3893 (_x39 : p true 3 6) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x9 : p false 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p false 2 4 := fun t => c48 h _x3 _x1 _x9 t h0 h1
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c761 h _x29 _x28 h3 t _x42 _x39
  have h5 : ¬ p true 1 5 := fun t => c757 h t _x28 h3 _x37 _x39 _x42
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h7 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 h6 h0 t
  have h8 : ¬ p false 2 6 := fun t => c398 h _x6 _x1 _x9 h6 h0 t
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c3892 h t h10 h5 h4 _x37 _x29 h3 _x38 _x32 _x41 _x35 _x28)
  have h12 : ¬ p true 0 3 := fun t => c181 h t h11 _x32 h10 h3 _x37
  have h13 : ¬ p true 0 6 := fun t => c159 h t h11 _x29 _x37 h3 h10
  have h14 : ¬ p true 0 2 := fun t => c161 h t h11 _x29 _x37 _x41 h10
  have h15 : ¬ p true 0 4 := fun t => c179 h t h11 _x32 h10 h9 _x37
  exact c1091 h h14 h12 h15 h13 h5 _x35 _x38 h4
theorem c3894 (_x9 : p false 1 4) (_x38 : ¬ p true 3 5) (_x11 : ¬ p false 1 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t _x35 _x7 _x6 _x4 _x3 _x2 _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 2 4 := fun t => c48 h _x3 _x1 _x9 t h3 h0
  have h6 : ¬ p false 1 3 := fun t => c102 h _x4 _x2 h3 h0 t _x9
  have h7 : ¬ p false 3 4 := fun t => c52 h _x2 _x1 _x9 t h0 h3
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h10 : ¬ p true 3 6 := fun t => c3893 h t h9 h8 _x9 _x38 h1 _x41 h2 _x35 h4 _x6 _x3 _x1
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c648 h _x4 _x2 h3 h0 h11 t
  have h13 : ¬ p false 1 5 := fun t => c590 h _x6 _x4 _x9 t h0 h11
  have h14 : ¬ p false 4 5 := fun t => c518 h _x6 _x1 _x9 t h0 h11
  exact c1262 h _x7 h6 h13 _x11 h5 h7 h14 h12
theorem c3895 (_x10 : p false 1 5) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c98 h _x4 _x2 _x14 _x10 _x8 t
  have h1 : ¬ p false 3 6 := fun t => c330 h _x6 _x2 _x14 _x10 _x8 t
  exact c2078 h _x12 h1 _x6 _x10 _x34 h0 _x5 _x8 _x4 _x14 _x40 _x42
theorem c3896 (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3435 h _x27 t _x22 _x31 _x33 _x29 _x37 _x38 _x32 _x34 _x36)
  have h1 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c465 h t h0 _x36 _x42 _x31 _x30
  exact c996 h _x22 h2 h1 _x27 _x29 _x33 _x37 _x38
theorem c3897 (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3896 h t _x22 _x37 _x31 _x33 _x40 _x29 _x36 _x34 _x30 _x38 _x32 _x42)
  have h1 : ¬ p true 0 2 := fun t => c443 h h0 t _x34 _x30 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c499 h h0 t _x40 _x30 _x28 _x36
  have h3 : ¬ p true 0 4 := fun t => c483 h h0 t _x40 _x31 _x28 _x36
  exact c1011 h _x22 h1 h3 h2 _x29 _x33 _x37 _x38
theorem c3898 (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3897 h t _x37 _x31 _x33 _x40 _x29 _x36 _x34 _x30 _x38 _x32 _x42 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 5 := fun t => c419 h t h0 _x32 _x36 _x34 _x40
  have h3 : ¬ p true 0 6 := fun t => c383 h t h0 _x28 _x34 _x40 _x42
  have h4 : ¬ p true 0 4 := fun t => c393 h t h0 _x28 _x36 _x42 _x40
  exact c991 h h1 h4 h2 h3 _x29 _x33 _x37 _x38
theorem c3899 (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c753 h _x30 _x28 t _x39 _x42 _x40
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p false 1 5 := fun t => c3895 h t h1 _x40 _x8 _x34 _x42 _x14 _x6 _x5 _x4 _x2
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 3 4 := fun t => c757 h h3 _x28 _x34 t _x39 _x42
  exact c3898 h h4 h3 _x28 h0 _x40 _x29 _x36 _x34 _x30 _x38 _x32 _x42
theorem c3900 (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1106 h _x22 _x23 t _x27 _x31 _x35 _x38 _x40)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1101 h _x22 _x23 t _x27 _x31 _x35 _x38 _x40)
  exact c241 h h1 h0 _x33 _x36 _x32 _x30
theorem c3901 (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3900 h t _x27 _x22 _x31 _x33 _x40 _x36 _x30 _x38 _x32 _x35)
  have h1 : ¬ p true 0 4 := fun t => c209 h t h0 _x33 _x39 _x32 _x30
  have h2 : ¬ p true 0 3 := fun t => c221 h t h0 _x36 _x32 _x30 _x37
  exact c1096 h _x22 h2 h1 _x27 _x31 _x35 _x38 _x40
theorem c3902 (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3901 h t _x22 _x31 _x33 _x37 _x40 _x36 _x39 _x30 _x38 _x32 _x35)
  have h1 : ¬ p true 0 2 := fun t => c207 h h0 t _x33 _x37 _x30 _x32
  have h2 : ¬ p true 0 4 := fun t => c261 h h0 t _x37 _x33 _x28 _x32
  have h3 : ¬ p true 0 3 := fun t => c243 h h0 t _x37 _x30 _x28 _x36
  exact c1111 h _x22 h1 h3 h2 _x31 _x35 _x38 _x40
theorem c3903 (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 _x8 t h1 h0
  have h3 : ¬ p false 2 3 := fun t => c36 h _x4 _x1 _x8 t h0 h1
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h3 t)
  have h6 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 h4 _x39 _x42
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c3902 h t h6 h5 h4 _x40 _x36 _x39 _x30 _x38 _x32 _x35 _x28)
  have h8 : ¬ p true 0 3 := fun t => c181 h t h7 _x32 _x36 _x34 h4
  have h9 : ¬ p true 0 2 := fun t => c173 h t h7 _x30 h4 _x39 _x36
  have h10 : ¬ p true 0 6 := fun t => c147 h t h7 _x28 _x34 h4 _x39
  have h11 : ¬ p true 0 4 := fun t => c179 h t h7 _x32 _x36 h5 h4
  exact c1091 h h9 h8 h11 h10 h6 _x35 _x38 _x40
theorem c3904 (_x8 : p false 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : ¬ p false 2 6 := fun t => c278 h _x6 _x1 _x8 h0 h1 t
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c3903 h t h3 _x8 _x34 _x39 _x30 _x38 _x32 _x42 _x35 _x28 _x4 _x2 _x1)
  have h5 : ¬ p true 1 3 := fun t => c761 h t _x28 _x34 h4 _x42 _x39
  exact c3899 h h4 h5 h3 _x8 _x34 _x39 _x30 _x38 _x32 _x42 h1 _x28 _x6 _x5 _x4 _x2
theorem c3905 (_x36 : p true 2 6) (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3892 h t _x36 _x31 _x40 _x37 _x29 _x34 _x38 _x32 _x41 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c181 h t h0 _x32 _x36 _x34 _x37
  have h2 : ¬ p true 0 6 := fun t => c159 h t h0 _x29 _x37 _x34 _x36
  have h3 : ¬ p true 0 2 := fun t => c161 h t h0 _x29 _x37 _x41 _x36
  have h4 : ¬ p true 0 4 := fun t => c163 h t h0 _x29 _x39 _x36 _x34
  exact c1091 h h3 h1 h4 h2 _x31 _x35 _x38 _x40
theorem c3906 (_x23 : ¬ p true 0 2) (_x27 : ¬ p true 0 6) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1106 h _x22 _x23 t _x27 _x31 _x35 _x38 _x40)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1101 h _x22 _x23 t _x27 _x31 _x35 _x38 _x40)
  exact c247 h h1 h0 _x39 _x32 _x28 _x34
theorem c3907 (_x23 : p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : ¬ p true 0 4 := fun t => c209 h t _x23 _x33 _x39 _x32 _x30
  have h1 : ¬ p true 0 3 := fun t => c217 h t _x23 _x34 _x41 _x32 _x29
  exact c3206 h _x22 h0 h1 _x38 _x31 _x30 _x33 _x40 _x41 _x35 _x29
theorem c3908 (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 2 := fun t => c3907 h t _x22 _x33 _x31 _x40 _x29 _x34 _x39 _x30 _x38 _x32 _x41 _x35
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c3906 h h0 t _x22 _x31 _x40 _x34 _x39 _x38 _x32 _x35 _x28)
  have h2 : ¬ p true 0 4 := fun t => c257 h h1 t _x34 _x33 _x29 _x32
  have h3 : ¬ p true 0 3 := fun t => c239 h h1 t _x33 _x34 _x30 _x32
  exact c3206 h _x22 h2 h3 _x38 _x31 _x30 _x33 _x40 _x41 _x35 _x29
theorem c3909 (_x33 : p true 2 3) (_x31 : ¬ p true 1 5) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3908 h t _x33 _x31 _x40 _x29 _x34 _x39 _x30 _x38 _x32 _x41 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c149 h t h0 _x28 _x34 _x41 _x39
  have h2 : ¬ p true 0 4 := fun t => c183 h t h0 _x32 _x39 _x33 _x34
  exact c3207 h h2 h1 _x38 _x31 _x30 _x33 _x39 _x34 _x40 _x41 _x35 _x29
theorem c3910 (_x37 : p true 3 4) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 4 5 := fun t => c761 h _x29 _x28 _x34 t _x42 _x39
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p true 1 5 := fun t => c757 h t _x28 _x34 _x37 _x39 _x42
  have h4 : ¬ p true 2 6 := fun t => c3905 h t h3 _x37 h0 _x29 _x34 _x39 _x38 _x32 _x41 _x35 _x28
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 2 3 := fun t => c724 h _x6 _x4 h1 h2 t h5
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  exact c3909 h h7 h3 _x28 h0 _x29 _x34 _x39 _x30 _x38 _x32 _x41 _x35
theorem c3911 (_x31 : ¬ p true 1 5) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p true 2 3 := fun t => c3909 h t _x31 _x28 _x40 _x29 _x34 _x39 _x30 _x38 _x32 _x41 _x35
  have h3 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 h1 h0 _x16 t
  exact c12 h h3 h2
theorem c3912 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : ¬ p false 1 6 := fun t => c3871 h t _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : ¬ p true 3 5 := fun t => c3889 h t _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h4 : ¬ p false 1 4 := fun t => c3894 h t h3 h2 _x41 h1 h0 _x6 _x4 _x3 _x2 _x1
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h1 h0 _x6 _x4 _x3 _x2 _x1)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h11 : ¬ p false 1 3 := fun t => c3904 h t _x34 _x39 h5 h3 h7 h8 h1 h10 _x6 _x5 _x4 _x2 _x1
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c761 h h12 h10 _x34 t h8 _x39
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p true 3 4 := fun t => c3910 h t h12 _x34 _x39 h5 h3 h7 _x41 h8 h1 h10 _x6 _x4
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c686 h _x6 _x3 h16 h14 h9 t
  have h18 : ¬ p false 4 6 := fun t => c646 h _x6 _x2 h9 h6 h16 t
  have h19 : ¬ p false 3 6 := fun t => c650 h _x6 _x2 h9 h14 h16 t
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c3911 h t h16 h13 h12 _x34 _x39 h5 h3 h7 _x41 h1 h10 _x2 _x1)
  have h21 : ¬ p true 2 3 := fun t => c829 h h20 h5 _x34 t _x39 h8
  have h22 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h23 : ¬ p false 1 5 := fun t => c68 h _x2 _x1 t h14 h16 h22
  have h24 : ¬ p false 5 6 := fun t => c714 h _x6 _x4 h16 h22 h9 t
  exact c1362 h h0 h11 h4 h23 h17 h19 h18 h24
theorem c3913 (_x40 : p true 4 5) (_x20 : ¬ p false 4 6) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t _x17 h0 h1
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 h1 h0 _x17 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 2 3 := fun t => c753 h h5 h6 t _x39 _x42 _x40
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c62 h _x4 _x1 t _x17 h8 h1
  have h10 : ¬ p false 5 6 := fun t => c706 h _x6 _x4 h1 h8 _x17 t
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c1362 h _x7 h2 _x9 h9 t h4 _x20 h10)
  have h13 : ¬ p false 3 4 := fun t => c718 h _x6 _x4 t _x17 h0 h12
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c779 h h11 h6 t _x39 h14 _x40
  exact c3251 h h7 _x42 h3 _x32 _x39 h14 h11 _x34 _x40 h15 _x41 _x35
theorem c3914 (_x31 : ¬ p true 1 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h1 h0 _x13
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h5 : ¬ p false 2 3 := fun t => c62 h _x4 _x1 h4 h1 t _x13
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c3902 h t _x31 h6 _x37 _x40 _x36 _x39 _x30 _x38 _x32 _x35 _x28)
  have h8 : ¬ p true 0 2 := fun t => c161 h t h7 h3 _x37 _x41 _x36
  have h9 : ¬ p true 0 6 := fun t => c143 h t h7 _x28 h6 _x37 _x41
  have h10 : ¬ p true 0 3 := fun t => c153 h t h7 _x28 _x36 _x41 _x37
  have h11 : ¬ p true 0 4 := fun t => c179 h t h7 _x32 _x36 h6 _x37
  exact c1091 h h8 h10 h11 h9 _x31 _x35 _x38 _x40
theorem c3915 (_x12 : p false 2 3) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x8 : ¬ p false 1 3) (_x18 : ¬ p false 3 6) (_x13 : p false 2 4) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c62 h _x4 _x1 t _x17 _x12 _x13
  have h1 : ¬ p false 5 6 := fun t => c706 h _x6 _x4 _x13 _x12 _x17 t
  exact c1362 h _x7 _x8 _x9 h0 _x15 _x18 _x20 h1
theorem c3916 (_x37 : p true 3 4) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c3914 h t _x37 _x36 _x40 _x13 _x39 _x30 _x38 _x32 _x41 _x35 _x28 _x4 _x1)
  exact c837 h h0 _x30 _x37 _x33 _x36 _x42
theorem c3917 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : ¬ p false 1 6 := fun t => c3871 h t _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : ¬ p true 3 5 := fun t => c3889 h t _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h4 : ¬ p false 1 4 := fun t => c3894 h t h3 h2 _x41 h1 h0 _x6 _x4 _x3 _x2 _x1
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h1 h0 _x6 _x4 _x3 _x2 _x1)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h11 : ¬ p true 2 4 := fun t => c3912 h t _x39 _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c710 h _x6 _x4 h12 h9 h6 t
  have h14 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h6 h9 h12
  have h15 : ¬ p false 4 6 := fun t => c690 h _x6 _x3 h6 h9 h12 t
  have h16 : ¬ p true 4 5 := fun t => c3913 h t h15 h11 _x39 h4 h6 h7 _x41 h8 h1 h0 _x6 _x4 _x1
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : ¬ p false 2 6 := fun t => c694 h _x6 _x3 h6 h17 h12 t
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p false 2 3 := fun t => c3915 h t h18 h15 h14 h13 h12 h4 h6 h0 _x6 _x4 _x1
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h22 : ¬ p true 3 4 := fun t => c3916 h t h21 h19 h16 h12 _x39 h5 h3 h7 _x41 h8 h1 h10 _x4 _x1
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h24 : ¬ p false 1 5 := fun t => c64 h _x2 _x1 t h6 h23 h12
  have h25 : ¬ p false 5 6 := fun t => c682 h _x6 _x3 h23 h12 h9 t
  exact c1362 h h0 h14 h4 h24 h18 h13 h15 h25
theorem c3918 (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3417 h _x27 t _x22 _x31 _x39 _x33 _x29 _x38 _x32 _x34 _x36)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c994 h _x22 _x25 t _x27 _x29 _x33 _x38 _x39)
  exact c459 h h1 h0 _x36 _x32 _x30 _x40
theorem c3919 (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c743 h _x32 _x28 t _x37 _x40 _x42
  have h1 : ¬ p true 1 3 := fun t => c789 h t _x28 _x36 _x42 _x40 _x37
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c3918 h t _x25 _x22 h0 h1 _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32)
  have h3 : ¬ p true 0 2 := fun t => c443 h h2 t _x34 _x30 _x31 _x42
  have h4 : ¬ p true 0 5 := fun t => c499 h h2 t _x40 _x30 _x28 _x36
  exact c1009 h _x22 h3 _x25 h4 h1 h0 _x38 _x39
theorem c3920 (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c743 h _x32 _x28 t _x37 _x40 _x42
  have h1 : ¬ p true 1 3 := fun t => c789 h t _x28 _x36 _x42 _x40 _x37
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c3919 h t _x22 _x37 _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32 _x42 _x28)
  have h3 : ¬ p true 0 5 := fun t => c481 h t h2 _x34 _x36 _x32 _x31
  have h4 : ¬ p true 0 2 := fun t => c437 h h2 t _x28 _x31 _x42 _x41
  have h5 : ¬ p true 0 6 := fun t => c475 h t h2 _x34 _x28 _x31 _x42
  exact c999 h _x22 h4 h3 h5 h1 h0 _x38 _x39
theorem c3921 (_x37 : p true 3 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 1 3 := fun t => c789 h t _x28 _x36 _x42 _x40 _x37
  have h1 : ¬ p true 2 3 := fun t => c743 h _x32 _x28 t _x37 _x40 _x42
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3920 h t _x37 _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32 _x41 _x42 _x28)
  have h3 : ¬ p true 0 2 := fun t => c401 h t h2 _x30 _x40 _x42 _x36
  have h4 : ¬ p true 0 5 := fun t => c419 h t h2 _x32 _x36 _x34 _x40
  have h5 : ¬ p true 0 6 := fun t => c383 h t h2 _x28 _x34 _x40 _x42
  have h6 : ¬ p true 0 4 := fun t => c393 h t h2 _x28 _x36 _x42 _x40
  exact c989 h h3 h6 h4 h5 h0 h1 _x38 _x39
theorem c3922 (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c993 h _x22 _x25 t _x27 _x29 _x37 _x38 _x39)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c1003 h _x22 t _x25 _x27 _x29 _x37 _x38 _x39)
  exact c463 h h0 h1 _x36 _x41 _x30 _x31
theorem c3923 (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3922 h t _x25 _x22 _x29 _x37 _x31 _x36 _x39 _x30 _x38 _x41)
  have h1 : ¬ p true 0 2 := fun t => c443 h h0 t _x34 _x30 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c499 h h0 t _x40 _x30 _x28 _x36
  exact c1008 h _x22 h1 _x25 h2 _x29 _x37 _x38 _x39
theorem c3924 (_x22 : ¬ p true 0 1) (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 4 := fun t => c3921 h t _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32 _x41 _x42 _x28
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c3923 h t _x22 _x29 h0 _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x41 _x42 _x28)
  have h2 : ¬ p true 0 5 := fun t => c481 h t h1 _x34 _x36 _x32 _x31
  have h3 : ¬ p true 0 2 := fun t => c437 h h1 t _x28 _x31 _x42 _x41
  have h4 : ¬ p true 0 6 := fun t => c475 h t h1 _x34 _x28 _x31 _x42
  exact c998 h _x22 h3 h2 h4 _x29 h0 _x38 _x39
theorem c3925 (_x29 : ¬ p true 1 3) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 3 4 := fun t => c3921 h t _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32 _x41 _x42 _x28
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c3924 h t _x29 _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32 _x41 _x42 _x28)
  have h2 : ¬ p true 0 2 := fun t => c401 h t h1 _x30 _x40 _x42 _x36
  have h3 : ¬ p true 0 5 := fun t => c419 h t h1 _x32 _x36 _x34 _x40
  have h4 : ¬ p true 0 6 := fun t => c383 h t h1 _x28 _x34 _x40 _x42
  have h5 : ¬ p true 0 4 := fun t => c393 h t h1 _x28 _x36 _x42 _x40
  exact c988 h h2 h5 h3 h4 _x29 h0 _x38 _x39
theorem c3926 (_x27 : ¬ p true 0 6) (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1002 h _x22 t _x25 _x27 _x33 _x37 _x38 _x39)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c992 h _x22 _x25 t _x27 _x33 _x37 _x38 _x39)
  exact c459 h h1 h0 _x36 _x32 _x30 _x40
theorem c3927 (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3926 h t _x25 _x22 _x33 _x37 _x36 _x40 _x39 _x30 _x38 _x32)
  have h1 : ¬ p true 0 2 := fun t => c443 h h0 t _x34 _x30 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c499 h h0 t _x40 _x30 _x28 _x36
  exact c3072 h h2 _x25 h1 _x37 _x33 _x39 _x31 _x38 _x36 _x40 _x34
end A5.SevenCert
