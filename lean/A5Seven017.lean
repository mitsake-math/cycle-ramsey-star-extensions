import A5Seven016
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c3928 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c3925 h t _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32 _x41 _x42 _x28)
  have h1 : ¬ p true 2 3 := fun t => c791 h _x32 h0 t _x34 _x40 _x42
  have h2 : ¬ p true 3 4 := fun t => c3921 h t _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32 _x41 _x42 _x28
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c3927 h t _x22 h1 h2 _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32 _x42 _x28)
  have h4 : ¬ p true 0 5 := fun t => c481 h t h3 _x34 _x36 _x32 _x31
  have h5 : ¬ p true 0 2 := fun t => c437 h h3 t _x28 _x31 _x42 _x41
  have h6 : ¬ p true 0 6 := fun t => c475 h t h3 _x34 _x28 _x31 _x42
  exact c997 h _x22 h5 h4 h6 h1 h2 _x38 _x39
theorem c3929 (_x31 : p true 1 5) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c3921 h t _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32 _x41 _x42 _x28
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c3925 h t _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32 _x41 _x42 _x28)
  have h2 : ¬ p true 2 3 := fun t => c791 h _x32 h1 t _x34 _x40 _x42
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c3928 h t _x31 _x36 _x40 _x34 _x39 _x30 _x38 _x32 _x41 _x42 _x28)
  have h4 : ¬ p true 0 2 := fun t => c401 h t h3 _x30 _x40 _x42 _x36
  have h5 : ¬ p true 0 5 := fun t => c419 h t h3 _x32 _x36 _x34 _x40
  have h6 : ¬ p true 0 4 := fun t => c393 h t h3 _x28 _x36 _x42 _x40
  exact c3072 h h5 h6 h4 h0 h2 _x39 _x31 _x38 _x36 _x40 _x34
theorem c3930 (_x8 : p false 1 3) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p false 2 6 := fun t => c278 h _x6 _x1 _x8 h1 _x14 t
  have h3 : ¬ p false 1 5 := fun t => c330 h _x6 _x2 _x14 t _x8 h0
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  exact c3929 h h5 h4 _x28 _x40 _x34 _x39 _x30 _x38 _x32 _x41 _x42
theorem c3931 (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x11 : ¬ p false 1 6) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p false 2 4 := fun t => c710 h _x6 _x4 t _x14 h0 h1
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c13 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c648 h _x4 _x2 _x14 h0 h1 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 1 3 := fun t => c3930 h t _x40 h3 _x39 _x30 _x38 h5 _x41 _x42 _x14 h6 _x6 _x2 _x1
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c791 h h5 h8 t h3 _x40 _x42
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c722 h _x6 _x4 t _x14 h10 h1
  have h12 : ¬ p false 1 5 := fun t => c286 h _x6 _x1 t _x14 h10 h1
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c1262 h _x7 h7 h12 _x11 h2 t h11 h4)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h15 : ¬ p false 2 6 := fun t => c718 h _x6 _x4 h13 h0 _x14 t
  have h16 : ¬ p true 2 6 := fun t => c3929 h h14 t h6 _x40 h3 _x39 _x30 _x38 h5 _x41 _x42
  exact c15 h h15 h16
theorem c3932 (_x41 : p true 4 6) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h1 h0 _x6 _x4 _x3 _x2 _x1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h5 : ¬ p false 1 6 := fun t => c3871 h t _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c3889 h t _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c3894 h t h7 h5 _x41 h1 h0 _x6 _x4 _x3 _x2 _x1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c3917 h t _x41 _x6 _x5 _x4 _x3 _x2 _x1
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c710 h _x6 _x4 t h3 h8 h12
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 4 5 := fun t => c3931 h t h11 h10 h7 h5 _x41 h2 h3 h0 _x6 _x4 _x2 _x1
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 3 4 := fun t => c650 h _x6 _x2 h3 h16 t h12
  have h18 : ¬ p false 2 3 := fun t => c722 h _x6 _x4 h16 h3 t h12
  have h19 : ¬ p false 2 6 := fun t => c700 h _x4 _x3 h12 t h3 h16
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h23 : ¬ p true 1 5 := fun t => c745 h t h4 h21 h20 _x41 h2
  have h24 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h25 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 h3 h24 t h12
  have h26 : p true 1 3 := Classical.byContradiction (fun t => c8 h h25 t)
  have h27 : ¬ p true 0 3 := fun t => c3205 h t h7 h23 h10 h21 h14 h6 h15 h22 _x41 h1 h26
  have h28 : p true 0 1 := Classical.byContradiction (fun t => c3892 h t h22 h23 h15 h20 h26 h14 h7 h6 _x41 h1 h4)
  have h29 : ¬ p true 0 6 := fun t => c159 h t h28 h26 h20 h14 h22
  have h30 : ¬ p true 0 2 := fun t => c161 h t h28 h26 h20 _x41 h22
  have h31 : ¬ p true 0 4 := fun t => c179 h t h28 h6 h22 h21 h20
  exact c1091 h h30 h27 h31 h29 h23 h1 h7 h15
theorem c3933 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c3932 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h3 h2 _x6 _x4 _x3 _x2 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h7 : ¬ p true 1 6 := fun t => c759 h t h6 _x34 _x40 _x38 _x39
  have h8 : ¬ p true 1 3 := fun t => c761 h t h6 _x34 _x40 h4 _x39
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h11 : ¬ p false 2 4 := fun t => c422 h _x5 _x1 h9 h1 t h5
  have h12 : ¬ p false 4 5 := fun t => c424 h _x2 _x1 h9 h1 t h5
  have h13 : ¬ p false 1 5 := fun t => c452 h _x4 _x2 h5 t h9 h1
  have h14 : ¬ p false 5 6 := fun t => c336 h _x3 _x2 h5 t h9 h10
  have h15 : ¬ p false 2 6 := fun t => c352 h _x5 _x3 h10 h9 t h5
  exact c3296 h h1 h13 h11 h15 h12 h14 h10 h9 h2 _x5 _x4 _x2
theorem c3934 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x31 : p true 1 5) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3404 h t _x23 _x22 _x33 _x30 _x40 _x41 _x37 _x42 _x32 _x28)
  have h1 : ¬ p true 0 5 := fun t => c373 h h0 t _x31 _x29 _x33 _x36
  have h2 : ¬ p true 0 3 := fun t => c363 h h0 t _x38 _x31 _x28 _x36
  exact c1058 h _x22 _x23 h2 h1 _x30 _x37 _x40 _x41
theorem c3935 (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3934 h t _x22 _x36 _x31 _x29 _x30 _x37 _x33 _x32 _x40 _x38 _x41 _x42 _x28)
  have h1 : ¬ p true 0 5 := fun t => c325 h t h0 _x33 _x29 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c323 h t h0 _x33 _x29 _x31 _x42
  have h3 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  exact c1043 h _x22 h3 h1 h2 _x30 _x37 _x40 _x41
theorem c3936 (_x36 : p true 2 6) (_x31 : p true 1 5) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x29 : p true 1 3) (_x30 : ¬ p true 1 4) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3935 h t _x36 _x28 _x31 _x29 _x30 _x37 _x33 _x32 _x40 _x38 _x41 _x42)
  have h1 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h2 : ¬ p true 0 2 := fun t => c281 h t h0 _x29 _x38 _x42 _x36
  have h3 : ¬ p true 0 3 := fun t => c295 h t h0 _x31 _x42 _x36 _x33
  have h4 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  exact c1038 h h2 h3 h1 h4 _x30 _x37 _x40 _x41
theorem c3937 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c3932 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h3 h2 _x6 _x4 _x3 _x2 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h7 : ¬ p true 4 5 := fun t => c3933 h t _x34 _x39 _x38 _x6 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c424 h _x2 _x1 t h1 h8 h5
  have h10 : ¬ p false 2 3 := fun t => c674 h _x6 _x3 t h5 h8 h1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : ¬ p true 3 4 := fun t => c755 h h11 h6 _x34 t _x38 h4
  have h14 : ¬ p true 1 4 := fun t => c827 h h11 t _x34 h12 _x38 h4
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h15 h8 h5
  have h18 : ¬ p false 1 5 := fun t => c100 h _x3 _x2 h5 t h16 h15
  have h19 : ¬ p false 2 6 := fun t => c686 h _x6 _x3 h15 h8 h5 t
  have h20 : p true 1 3 := Classical.byContradiction (fun t => c8 h h17 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  exact c3936 h h22 h21 h6 h4 h20 h14 h13 h12 h11 h7 _x38 h0
theorem c3938 (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3526 h t _x41 _x30 _x31 _x39 _x37 _x33 _x29 _x42 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h2 : ¬ p true 0 2 := fun t => c281 h t h0 _x29 _x38 _x42 _x36
  have h3 : ¬ p true 0 3 := fun t => c295 h t h0 _x31 _x42 _x36 _x33
  have h4 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  exact c1040 h h2 h3 h1 h4 _x30 _x34 _x37 _x41
theorem c3939 (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 2 6 := fun t => c402 h _x5 _x1 h2 h1 t _x14
  have h4 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t h2 h0 _x14
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h7 : ¬ p true 3 4 := fun t => c779 h _x31 _x28 h5 _x39 t _x40
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p false 2 3 := fun t => c50 h _x5 _x1 h2 h8 t _x14
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  exact c3938 h h10 _x30 _x28 _x34 _x41 _x31 h7 h6 _x42 _x38 _x39 h5
theorem c3940 (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x35 : ¬ p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : ¬ p false 1 5 := fun t => c406 h _x6 _x1 t h1 h2 h0
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p false 1 6 := fun t => c422 h _x5 _x1 t h0 h2 h1
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c3939 h t _x40 h4 _x34 _x39 _x38 _x41 _x42 h1 _x28 _x5 _x3 _x1)
  have h8 : ¬ p true 2 3 := fun t => c753 h h7 _x28 t _x39 _x42 _x40
  have h9 : ¬ p true 2 6 := fun t => c781 h h7 _x28 t _x39 _x38 _x40
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h11 : ¬ p false 3 4 := fun t => c730 h _x6 _x5 h1 h10 t h0
  have h12 : ¬ p false 1 3 := fun t => c154 h _x6 _x1 t h10 h2 h0
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c8 h h12 t)
  exact c3284 h _x39 h14 _x34 h4 _x38 h13 h9 h6 _x42 _x40 h7 _x35
theorem c3941 (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x41 : ¬ p true 4 6) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1054 h _x22 _x23 t _x27 _x30 _x34 _x40 _x41)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1049 h _x22 _x23 t _x27 _x30 _x34 _x40 _x41)
  exact c361 h h1 h0 _x33 _x36 _x32 _x31
theorem c3942 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3941 h t _x23 _x22 _x36 _x30 _x33 _x40 _x31 _x32 _x34 _x41)
  have h1 : ¬ p true 0 5 := fun t => c373 h h0 t _x31 _x29 _x33 _x36
  have h2 : ¬ p true 0 3 := fun t => c363 h h0 t _x38 _x31 _x28 _x36
  exact c1059 h _x22 _x23 h2 h1 _x30 _x34 _x40 _x41
theorem c3943 (_x22 : ¬ p true 0 1) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3942 h t _x22 _x29 _x36 _x30 _x33 _x40 _x31 _x32 _x34 _x38 _x41 _x28)
  have h1 : ¬ p true 0 5 := fun t => c325 h t h0 _x33 _x29 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c323 h t h0 _x33 _x29 _x31 _x42
  have h3 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  exact c1044 h _x22 h3 h1 h2 _x30 _x34 _x40 _x41
theorem c3944 (_x29 : p true 1 3) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3943 h t _x29 _x36 _x30 _x33 _x40 _x31 _x32 _x34 _x38 _x41 _x42 _x28)
  have h1 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h2 : ¬ p true 0 2 := fun t => c281 h t h0 _x29 _x38 _x42 _x36
  have h3 : ¬ p true 0 3 := fun t => c295 h t h0 _x31 _x42 _x36 _x33
  have h4 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  exact c1039 h h2 h3 h1 h4 _x30 _x34 _x40 _x41
theorem c3945 (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 1 6 := fun t => c422 h _x5 _x1 t h0 h1 _x14
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : ¬ p false 2 6 := fun t => c402 h _x5 _x1 h4 h0 t _x14
  have h6 : ¬ p false 1 3 := fun t => c110 h _x5 _x3 t h4 h1 _x14
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  exact c3944 h h8 h7 _x28 _x30 _x33 _x40 _x31 h3 _x34 _x38 _x41 _x42
theorem c3946 (_x29 : p true 1 3) (_x36 : p true 2 6) (_x41 : ¬ p true 4 6) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x33 : p true 2 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3534 h t _x40 _x41 _x31 _x39 _x37 _x33 _x29 _x42 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h2 : ¬ p true 0 2 := fun t => c281 h t h0 _x29 _x38 _x42 _x36
  have h3 : ¬ p true 0 3 := fun t => c295 h t h0 _x31 _x42 _x36 _x33
  have h4 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  exact c1037 h h2 h3 h1 h4 _x34 _x37 _x40 _x41
theorem c3947 (_x36 : p true 2 6) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 3 4 := fun t => c787 h _x30 _x28 _x36 _x42 _x38 t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 1 3 := fun t => c40 h _x2 _x1 t h2 h0 _x14
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  exact c3946 h h4 _x36 _x41 _x31 _x34 _x28 _x40 h1 _x42 _x38 _x39 _x33
theorem c3948 (_x39 : p true 3 6) (_x38 : p true 3 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c3932 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h3 h2 _x6 _x4 _x3 _x2 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h7 : ¬ p true 2 4 := fun t => c3937 h t _x39 _x38 _x6 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c422 h _x5 _x1 t h1 h8 h5
  have h10 : ¬ p false 3 5 := fun t => c690 h _x6 _x3 t h5 h8 h1
  have h11 : ¬ p false 1 5 := fun t => c406 h _x6 _x1 t h5 h8 h1
  have h12 : ¬ p false 3 6 := fun t => c702 h _x5 _x3 t h1 h8 h5
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : ¬ p true 4 5 := fun t => c3940 h t h7 _x39 _x38 h0 h4 h3 h6 _x6 _x5 _x3 _x1
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c674 h _x6 _x3 t h5 h15 h1
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c3945 h t h17 h14 h13 h7 _x38 h0 h4 h5 h6 _x5 _x3 _x1)
  have h19 : ¬ p true 2 6 := fun t => c3947 h t h18 h17 h14 h13 h7 _x39 _x38 h0 h4 h5 h6 _x2 _x1
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h21 : ¬ p false 1 4 := fun t => c402 h _x5 _x1 t h1 h20 h5
  have h22 : ¬ p false 3 4 := fun t => c686 h _x6 _x3 t h15 h5 h20
  exact c1212 h h2 h21 h11 h9 h16 h22 h10 h12
theorem c3949 (_x10 : p false 1 5) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 3 := fun t => c330 h _x6 _x2 _x14 _x10 t _x18
  have h1 : ¬ p false 1 6 := fun t => c452 h _x4 _x2 _x14 _x10 t _x20
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c791 h h3 h2 _x33 _x34 _x40 _x42
theorem c3950 (_x9 : p false 1 4) (_x10 : ¬ p false 1 5) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 5 6 := fun t => c404 h _x2 _x1 _x9 _x20 t _x14
  have h1 : ¬ p false 2 6 := fun t => c402 h _x5 _x1 _x9 _x20 t _x14
  exact c1512 h _x7 _x12 _x13 h1 _x10 _x17 _x19 h0
theorem c3951 (_x8 : p false 1 3) (_x11 : p false 1 6) (_x10 : ¬ p false 1 5) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c336 h _x3 _x2 _x14 t _x11 _x8
  have h1 : ¬ p false 2 6 := fun t => c352 h _x5 _x3 _x8 _x11 t _x14
  exact c3296 h _x20 _x10 _x13 h1 _x19 h0 _x8 _x11 _x7 _x5 _x4 _x2
theorem c3952 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1156 h _x22 _x23 t _x26 _x32 _x36 _x39 _x41)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1151 h _x22 _x23 t _x26 _x32 _x36 _x39 _x41)
  exact c117 h h1 h0 _x33 _x28 _x31 _x40
theorem c3953 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c801 h _x30 _x29 _x33 t _x42 _x40
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c3952 h t _x23 _x22 h0 _x32 _x31 _x40 _x33 _x39 _x41 _x28)
  have h2 : ¬ p true 0 4 := fun t => c141 h h1 t _x37 _x33 _x28 _x31
  have h3 : ¬ p true 0 3 := fun t => c119 h h1 t _x33 _x34 _x30 _x31
  exact c2724 h _x42 _x41 _x37 _x28 _x32 h3 h2 _x30 _x23 _x33 _x22 _x29 _x40
theorem c3954 (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x34 : p true 2 4) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 6 := fun t => c801 h _x30 _x29 _x33 t _x42 _x40
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c3953 h t _x22 _x37 _x29 _x32 _x30 _x31 _x34 _x40 _x33 _x39 _x41 _x42 _x28)
  have h2 : ¬ p true 0 4 := fun t => c85 h t h1 _x33 _x29 _x31 _x40
  have h3 : ¬ p true 0 3 := fun t => c97 h t h1 _x34 _x40 _x31 _x29
  have h4 : ¬ p true 0 5 := fun t => c95 h t h1 _x34 _x37 _x29 _x31
  exact c1146 h _x22 h3 h2 h4 _x32 h0 _x39 _x41
theorem c3955 (_x38 : p true 3 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c3932 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h3 h2 _x6 _x4 _x3 _x2 _x1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h7 : ¬ p true 3 6 := fun t => c3948 h t _x38 _x6 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c648 h _x4 _x2 h5 t h8 h1
  have h10 : ¬ p false 2 3 := fun t => c728 h _x5 _x4 h1 h8 t h5
  have h11 : ¬ p false 4 5 := fun t => c652 h _x3 _x2 h5 t h1 h8
  have h12 : ¬ p false 2 4 := fun t => c702 h _x5 _x3 h8 h1 t h5
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h16 : ¬ p false 1 5 := fun t => c3949 h t h15 h14 h13 h8 h1 h4 h5 _x6 _x4 _x2
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p false 1 4 := fun t => c3950 h t h16 h12 h11 h10 h9 h1 h5 h2 _x5 _x2 _x1
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c827 h t h19 h15 h13 _x38 h4
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 1 3 := fun t => c3951 h t h21 h16 h12 h11 h1 h5 h2 _x5 _x4 _x3 _x2
  have h23 : p true 1 3 := Classical.byContradiction (fun t => c8 h h22 t)
  have h24 : ¬ p true 2 6 := fun t => c801 h h19 h23 h13 t h4 h14
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h24)
  have h26 : ¬ p false 3 4 := fun t => c720 h _x5 _x4 t h8 h25 h5
  have h27 : p true 3 4 := Classical.byContradiction (fun t => c16 h h26 t)
  have h28 : p true 0 1 := Classical.byContradiction (fun t => c3954 h t h27 h23 h20 h19 h17 h15 h14 h13 h7 h0 h4 h6)
  have h29 : ¬ p true 0 5 := fun t => c47 h t h28 h19 h15 h13 _x38
  have h30 : ¬ p true 0 3 := fun t => c29 h t h28 h6 h15 h14 _x38
  have h31 : ¬ p true 0 4 := fun t => c25 h t h28 h6 h13 _x38 h14
  have h32 : ¬ p true 0 2 := fun t => c65 h t h28 h17 _x38 h27 h15
  exact c1141 h h32 h30 h31 h29 h20 h24 h7 h0
theorem c3956 (_x6 : p false 0 6) (_x5 : p false 0 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 2 5 := fun t => c3755 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3860 h t h2 h0 _x6 _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 4 6 := fun t => c3932 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 3 5 := fun t => c3955 h t _x6 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c646 h _x6 _x2 h3 h8 t h6
  have h10 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h3 h8 t h6
  have h11 : ¬ p false 2 4 := fun t => c690 h _x6 _x3 h8 h3 t h6
  have h12 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 h8 h3 t h6
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h17 : ¬ p true 1 5 := fun t => c757 h t h1 h15 h13 h14 h4
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 1 4 := fun t => c450 h _x6 _x2 h3 h18 t h6
  have h20 : ¬ p false 1 6 := fun t => c572 h _x4 _x3 h8 h18 t h6
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p false 1 3 := fun t => c3904 h t h15 h14 h21 h7 h22 h4 h2 h1 _x6 _x5 _x4 _x2 _x1
  have h24 : p true 1 3 := Classical.byContradiction (fun t => c8 h h23 t)
  have h25 : ¬ p true 4 5 := fun t => c761 h h24 h1 h15 t h4 h14
  have h26 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h25)
  have h27 : ¬ p false 2 3 := fun t => c674 h _x6 _x3 t h3 h26 h6
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c12 h h27 t)
  have h29 : p true 0 1 := Classical.byContradiction (fun t => c3902 h t h17 h28 h13 h25 h16 h14 h21 h7 h22 h2 h1)
  have h30 : ¬ p true 0 3 := fun t => c181 h t h29 h22 h16 h15 h13
  have h31 : ¬ p true 0 6 := fun t => c159 h t h29 h24 h13 h15 h16
  have h32 : ¬ p true 0 2 := fun t => c173 h t h29 h21 h13 h14 h16
  have h33 : ¬ p true 0 4 := fun t => c179 h t h29 h22 h16 h28 h13
  exact c1091 h h32 h30 h33 h31 h17 h2 h7 h25
theorem c3957 (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 0 3 := fun t => c675 h _x27 t _x33 _x35 _x40 _x41
  have h1 : ¬ p true 0 4 := fun t => c711 h _x27 t _x34 _x35 _x38 _x39
  have h2 : ¬ p true 0 5 := fun t => c739 h _x27 t _x40 _x34 _x33 _x39
  have h3 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 _x40 _x38 _x39
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c2377 h _x34 t h1 h0 _x33 _x30 _x27 _x38 _x39 _x40 _x41)
  have h6 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 h4 _x7 t _x21
  have h7 : ¬ p true 2 6 := fun t => c2934 h h5 h2 h1 h0 h3 _x34 t _x41 _x40 _x39 _x38 _x35 _x33
  exact c15 h h6 h7
theorem c3958 (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c739 h _x27 t _x40 _x34 _x33 _x39
  have h1 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 _x40 _x38 _x39
  have h2 : ¬ p true 0 4 := fun t => c711 h _x27 t _x34 _x35 _x38 _x39
  have h3 : ¬ p true 0 3 := fun t => c675 h _x27 t _x33 _x35 _x40 _x41
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c3957 h t _x35 _x33 _x38 _x40 _x7 _x34 _x39 _x41 _x21 _x27 _x5 _x4)
  have h5 : ¬ p true 1 6 := fun t => c843 h t h4 _x40 _x35 _x33 _x39
  have h6 : ¬ p true 1 2 := fun t => c769 h h4 t _x35 _x38 _x39 _x41
  have h7 : ¬ p true 1 5 := fun t => c849 h t h4 _x41 _x39 _x33 _x35
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c909 h h1 h3 h2 h0 h6 t h7 h5)
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h11 : ¬ p false 3 5 := fun t => c320 h _x3 _x2 _x7 h8 _x21 t
  have h12 : ¬ p false 2 4 := fun t => c476 h _x5 _x4 t _x7 h8 _x21
  have h13 : ¬ p false 4 5 := fun t => c440 h _x4 _x2 _x7 h8 _x21 t
  have h14 : ¬ p false 2 3 := fun t => c356 h _x5 _x3 t _x7 h8 _x21
  have h15 : ¬ p true 2 6 := fun t => c2934 h h9 h0 h2 h3 h1 _x34 t _x41 _x40 _x39 _x38 _x35 _x33
  have h16 : ¬ p false 3 6 := fun t => c316 h _x3 _x2 _x7 h10 _x21 t
  have h17 : ¬ p false 4 6 := fun t => c436 h _x4 _x2 _x7 h10 _x21 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h19 : ¬ p false 1 3 := fun t => c348 h _x5 _x3 t _x7 h18 _x21
  have h20 : ¬ p false 1 4 := fun t => c468 h _x5 _x4 t _x7 h18 _x21
  exact c1612 h h19 h14 h11 h16 h20 h12 h13 h17
theorem c3959 (_x30 : ¬ p true 1 4) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c739 h _x27 t _x40 _x34 _x33 _x39
  have h1 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 _x40 _x38 _x39
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t h2 _x7 _x14
  have h4 : ¬ p false 1 6 := fun t => c456 h _x4 _x2 _x14 _x21 t h2
  have h5 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 h2 _x7 t _x21
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h9 : ¬ p true 1 2 := fun t => c759 h h7 t _x34 _x40 _x38 _x39
  have h10 : ¬ p true 1 5 := fun t => c857 h h7 t _x38 h6 _x34 h8
  have h11 : ¬ p true 0 3 := fun t => c695 h _x27 t _x38 _x40 _x34 h8
  have h12 : ¬ p true 0 4 := fun t => c725 h _x27 t _x40 _x38 _x33 h8
  have h13 : ¬ p true 1 3 := fun t => c815 h h7 t _x38 _x40 _x34 h8
  exact c911 h h1 h11 h12 h0 h9 h13 _x30 h10
theorem c3960 (_x11 : p false 1 6) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 6 := fun t => c388 h _x4 _x1 _x7 _x14 _x21 t
  have h1 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 _x7 _x14 _x21 t
  have h2 : ¬ p false 2 4 := fun t => c426 h _x4 _x1 _x11 _x21 _x14 t
  have h3 : ¬ p false 1 4 := fun t => c456 h _x4 _x2 _x14 _x21 _x11 t
  have h4 : ¬ p false 1 3 := fun t => c336 h _x3 _x2 _x14 _x21 _x11 t
  have h5 : ¬ p false 2 3 := fun t => c306 h _x3 _x1 _x11 _x21 _x14 t
  have h6 : ¬ p false 3 5 := fun t => c320 h _x3 _x2 _x7 _x11 _x21 t
  have h7 : ¬ p false 4 5 := fun t => c440 h _x4 _x2 _x7 _x11 _x21 t
  exact c1612 h h4 h5 h6 h1 h3 h2 h7 h0
theorem c3961 (_x33 : p true 2 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p true 2 5 := fun t => c3958 h t _x33 _x38 _x40 _x7 _x34 _x39 _x41 _x21 h1 _x5 _x4 _x3 _x2
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : ¬ p false 3 6 := fun t => c268 h _x3 _x1 _x7 h3 _x21 t
  have h5 : ¬ p false 4 6 := fun t => c388 h _x4 _x1 _x7 h3 _x21 t
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c3959 h t h3 _x33 _x38 _x40 _x7 _x34 _x39 _x21 h1 _x5 _x4 _x3 _x2)
  have h7 : ¬ p false 1 6 := fun t => c3960 h t h3 _x7 _x21 _x4 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c845 h h8 h6 _x40 _x38 _x33 t
  have h10 : ¬ p true 1 5 := fun t => c855 h h8 t _x38 _x33 _x34 _x41
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h13 : ¬ p false 1 3 := fun t => c348 h _x5 _x3 t _x7 h11 _x21
  have h14 : ¬ p false 1 4 := fun t => c468 h _x5 _x4 t _x7 h11 _x21
  have h15 : ¬ p false 3 5 := fun t => c272 h _x3 _x1 _x7 h11 _x21 t
  have h16 : ¬ p false 4 5 := fun t => c392 h _x4 _x1 _x7 h11 _x21 t
  have h17 : ¬ p false 2 4 := fun t => c414 h _x4 _x1 h12 _x21 h11 t
  have h18 : ¬ p false 2 3 := fun t => c294 h _x3 _x1 h12 _x21 h11 t
  exact c1612 h h13 h18 h15 h4 h14 h17 h16 h5
theorem c3962 (_x14 : ¬ p false 2 5) (_x28 : ¬ p true 1 2) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c356 h _x5 _x3 _x12 _x7 t _x21
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p false 3 6 := fun t => c264 h _x5 _x1 _x7 _x12 t _x21
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 4 := fun t => c711 h h4 t _x34 h5 _x38 _x39
  have h7 : ¬ p true 0 3 := fun t => c691 h h4 t _x38 h5 _x34 _x41
  have h8 : ¬ p true 1 3 := fun t => c811 h h1 t _x38 h5 _x34 _x41
  have h9 : ¬ p true 1 4 := fun t => c831 h h1 t _x34 h5 _x38 _x39
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : ¬ p false 4 6 := fun t => c552 h _x5 _x3 h10 h11 t _x21
  have h13 : ¬ p false 2 6 := fun t => c276 h _x5 _x1 h10 _x12 t _x21
  have h14 : ¬ p false 4 5 := fun t => c114 h _x5 _x3 _x12 _x7 h11 t
  have h15 : ¬ p false 3 5 := fun t => c130 h _x5 _x4 h11 _x7 _x12 t
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c1866 h t _x14 h15 h14 h3 h0 h13 h2)
  have h17 : ¬ p false 3 4 := fun t => c2399 h h16 h12 _x7 _x1 h2 h0 _x2 h3 _x14 _x12 _x4 t
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c853 h h1 t h5 _x34 h18 _x39
  have h20 : ¬ p true 0 5 := fun t => c733 h h4 t h5 _x34 h18 _x39
  exact c911 h _x23 h7 h6 h20 _x28 h8 h9 h19
theorem c3963 (_x35 : p true 2 5) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c811 h _x32 t _x38 _x35 _x34 _x41
  have h1 : ¬ p true 1 4 := fun t => c831 h _x32 t _x34 _x35 _x38 _x39
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c132 h _x5 _x4 h3 h2 _x12 _x14
theorem c3964 (_x9 : p false 1 4) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c356 h _x5 _x3 _x12 _x7 t _x21
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 _x14
  have h3 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 _x9 _x7 t _x21
  have h4 : ¬ p false 1 5 := fun t => c120 h _x4 _x3 _x12 _x14 t _x9
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  exact c857 h h1 h7 _x38 h5 _x34 h6
theorem c3965 (_x36 : p true 2 6) (_x30 : p true 1 4) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 1 5 := fun t => c833 h t _x30 _x34 _x36 _x39 _x38
  have h1 : ¬ p true 1 3 := fun t => c815 h _x32 t _x38 _x40 _x34 _x36
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  exact c2023 h h3 _x1 _x14 _x3 _x5 _x12 _x7 h2 _x2
theorem c3966 (_x38 : p true 3 5) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p true 0 2 := fun t => c639 h h1 t _x34 _x40 _x38 _x39
  have h3 : ¬ p true 2 3 := fun t => c3961 h t _x38 _x40 _x7 _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c356 h _x5 _x3 h4 _x7 t _x21
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h7 : ¬ p true 1 2 := fun t => c759 h h6 t _x34 _x40 _x38 _x39
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c3962 h t h7 h4 h2 _x38 _x7 _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p true 2 5 := fun t => c3963 h t h8 h6 h4 _x38 _x34 _x39 _x41 _x5 _x4
  have h10 : ¬ p false 1 4 := fun t => c3964 h t h8 h4 _x38 _x7 _x34 _x21 _x5 _x4 _x3
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c575 h h1 t _x38 _x40 h11 h6
  have h13 : ¬ p true 2 6 := fun t => c3965 h t h11 h8 h6 h4 _x38 _x40 _x7 _x34 _x39 _x5 _x3 _x2 _x1
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c348 h _x5 _x3 t _x7 h14 _x21
  have h16 : ¬ p false 1 5 := fun t => c294 h _x3 _x1 t _x21 h14 h4
  have h17 : ¬ p false 3 4 := fun t => c716 h _x5 _x4 t h4 h14 _x21
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h21 : ¬ p true 0 4 := fun t => c605 h h1 t _x40 _x38 h18 h6
  exact c3227 h h21 h12 h3 h7 h19 h6 _x38 h20 _x39 _x40 h13 _x41 h9 h18
theorem c3967 (_x35 : p true 2 5) (_x37 : p true 3 4) (_x31 : ¬ p true 1 5) (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 3 := fun t => c675 h _x27 t _x33 _x35 _x40 _x41
  have h1 : ¬ p true 0 4 := fun t => c723 h _x27 t _x40 _x35 _x33 _x39
  have h2 : ¬ p true 0 2 := fun t => c651 h _x27 t _x35 _x40 _x37 _x39
  have h3 : ¬ p true 1 3 := fun t => c795 h _x32 t _x33 _x35 _x40 _x41
  have h4 : ¬ p true 1 2 := fun t => c771 h _x32 t _x35 _x40 _x37 _x39
  have h5 : ¬ p true 1 4 := fun t => c843 h _x32 t _x40 _x35 _x33 _x39
  exact c911 h h2 h0 h1 _x26 h4 h3 h5 _x31
theorem c3968 (_x33 : p true 2 3) (_x15 : ¬ p false 2 6) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 _x7 t h1 h2
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h6 : ¬ p true 0 5 := fun t => c739 h h5 t _x40 _x34 _x33 _x39
  have h7 : ¬ p true 1 5 := fun t => c859 h h4 t _x40 _x34 _x33 _x39
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c316 h _x3 _x2 _x7 h8 h1 t
  have h10 : ¬ p false 3 4 := fun t => c78 h _x4 _x2 _x7 h8 h2 t
  have h11 : ¬ p false 2 4 := fun t => c126 h _x4 _x3 h2 h8 _x7 t
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h13 : ¬ p true 2 5 := fun t => c3967 h t h12 h7 h6 _x33 h4 _x40 _x39 _x41 h5
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c128 h _x4 _x3 h2 h14 _x7 t
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1816 h h15 h11 h10 t _x6 h3 _x15 h9)
  have h18 : ¬ p true 1 3 := fun t => c3810 h h7 _x38 h0 _x39 _x34 _x33 h16 t h4 _x41 _x42 h13
  have h19 : ¬ p false 1 3 := fun t => c72 h _x4 _x2 _x7 t h2 h17
  exact c8 h h19 h18
theorem c3969 (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x36 : p true 2 6) (_x11 : ¬ p false 1 6) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c130 h _x5 _x4 t _x7 _x12 _x17
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p false 4 5 := fun t => c24 h _x4 _x1 _x7 _x12 _x17 t
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 0 2 := fun t => c455 h h5 t h6 _x40 h1 h3
  have h8 : ¬ p true 1 3 := fun t => c821 h h1 t _x39 _x36 h6 _x40
  have h9 : ¬ p true 0 5 := fun t => c497 h h5 t h6 _x34 h1 h3
  have h10 : ¬ p true 0 1 := fun t => c399 h h5 t h1 _x40 h6 _x36
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h12 : ¬ p false 2 4 := fun t => c134 h _x5 _x4 t _x7 h11 _x17
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c2022 h _x18 t h2 h0 _x11 h12 h4 h11 _x3 _x5 _x7)
  have h14 : ¬ p false 1 5 := fun t => c2399 h t _x20 _x7 _x1 _x18 _x11 _x2 h4 _x14 _x12 _x4 h13
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c2529 h h1 h10 h15 t _x36 h7 h9 _x34 _x41 _x39 h6)
  exact c479 h h5 h16 _x34 h6 h15 h3
theorem c3970 (_x40 : p true 4 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : ¬ p true 3 5 := fun t => c3966 h t _x40 _x7 _x34 _x39 _x41 h0 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 _x7 t h0 h3
  have h5 : ¬ p false 2 6 := fun t => c272 h _x3 _x1 _x7 t h0 h3
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 2 3 := fun t => c3968 h t h5 h2 _x40 _x7 _x34 _x39 _x41 _x42 h1 _x4 _x3 _x2
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c264 h _x5 _x1 _x7 h8 t h0
  have h10 : ¬ p false 1 4 := fun t => c130 h _x5 _x4 t _x7 h8 h3
  have h11 : ¬ p false 4 5 := fun t => c24 h _x4 _x1 _x7 h8 h3 t
  have h12 : ¬ p false 4 6 := fun t => c628 h _x4 _x2 h8 h3 h0 t
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c3969 h t h12 h9 h8 h6 h4 h3 _x40 _x7 _x34 _x39 _x41 _x5 _x4 _x3 _x2 _x1)
  have h14 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h13 h3 t
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c1816 h h10 t h14 h11 h1 h4 h5 h9)
  have h16 : ¬ p false 1 3 := fun t => c134 h _x5 _x4 h15 _x7 t h3
  have h17 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h3 t _x7 h15
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h16 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  exact c819 h h19 h18 _x39 h6 _x34 _x40
theorem c3971 (_x38 : p true 3 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x32 : p true 1 6) (_x19 : p false 4 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 5 := fun t => c735 h _x27 t _x38 _x33 _x34 _x41
  have h1 : ¬ p true 1 5 := fun t => c855 h _x32 t _x38 _x33 _x34 _x41
  have h2 : ¬ p true 0 4 := fun t => c711 h _x27 t _x34 _x35 _x38 _x39
  have h3 : ¬ p true 0 3 := fun t => c691 h _x27 t _x38 _x35 _x34 _x41
  have h4 : ¬ p true 1 3 := fun t => c811 h _x32 t _x38 _x35 _x34 _x41
  have h5 : ¬ p true 1 4 := fun t => c831 h _x32 t _x34 _x35 _x38 _x39
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h7 : ¬ p false 3 4 := fun t => c80 h _x3 _x2 _x7 h6 _x19 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c767 h _x32 t _x35 _x38 h8 _x41
  have h10 : ¬ p true 0 2 := fun t => c647 h _x27 t _x35 _x38 h8 _x41
  exact c911 h h10 h3 h2 h0 h9 h4 h5 h1
theorem c3972 (_x35 : p true 2 5) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 1 6 := fun t => c440 h _x4 _x2 _x7 t h0 h1
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 3 5 := fun t => c3971 h t _x35 _x33 h3 h1 _x7 _x34 _x39 _x41 _x27 _x3 _x2
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 1 3 := fun t => c72 h _x4 _x2 _x7 t h5 h1
  have h7 : ¬ p false 1 4 := fun t => c76 h _x3 _x2 _x7 t h1 h5
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 h9 h8 _x39
  have h11 : ¬ p true 0 1 := fun t => c155 h _x27 t h8 _x33 _x34 _x41
  have h12 : ¬ p true 0 4 := fun t => c257 h _x27 t _x34 _x33 h8 h3
  have h13 : ¬ p true 0 3 := fun t => c231 h _x27 t h8 h9 _x34 _x36
  have h14 : ¬ p true 1 5 := fun t => c823 h t h8 _x39 _x41 _x34 _x35
  exact c1108 h h11 h10 h13 h12 h14 h4 _x40 _x42
theorem c3973 (_x33 : p true 2 3) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 4 5 := fun t => c3970 h t _x7 _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p false 1 6 := fun t => c440 h _x4 _x2 _x7 t h0 h2
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : ¬ p false 2 6 := fun t => c392 h _x4 _x1 _x7 t h0 h2
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c3972 h t _x33 h6 h1 _x7 _x34 _x39 _x41 _x42 h8 _x4 _x3 _x2
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c388 h _x4 _x1 _x7 h10 h0 t
  have h12 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 h10 h2
  have h13 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 h10 h2 t
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c8 h h12 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h16 : ¬ p true 1 4 := fun t => c3212 h t _x33 h14 h9 _x39 _x34 h15 h4 h1 h6 _x41
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c128 h _x4 _x3 t h10 _x7 h17
  have h19 : ¬ p false 2 3 := fun t => c114 h _x5 _x3 t _x7 h17 h2
  exact c1716 h h12 h19 h13 h18 h7 h3 h5 h11
theorem c3974 (_x7 : p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 4 5 := fun t => c3970 h t _x7 _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p false 2 6 := fun t => c392 h _x4 _x1 _x7 t h0 h2
  have h4 : ¬ p false 1 6 := fun t => c440 h _x4 _x2 _x7 t h0 h2
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : ¬ p true 2 3 := fun t => c3973 h t _x7 _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c24 h _x4 _x1 _x7 h8 t h2
  have h10 : ¬ p false 1 5 := fun t => c116 h _x4 _x3 h8 _x7 t h2
  have h11 : ¬ p false 3 4 := fun t => c22 h _x5 _x1 _x7 h8 t h2
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  exact c857 h h6 h13 h12 h14 _x34 h5
theorem c3975 (_x38 : p true 3 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 1 3 := fun t => c773 h t _x28 _x35 _x40 _x41 _x39
  have h1 : ¬ p true 0 4 := fun t => c723 h _x27 t _x40 _x35 _x33 _x39
  have h2 : ¬ p true 0 3 := fun t => c675 h _x27 t _x33 _x35 _x40 _x41
  have h3 : ¬ p true 1 4 := fun t => c769 h t _x28 _x35 _x38 _x39 _x41
  exact c2377 h _x34 h0 h1 h2 _x33 h3 _x27 _x38 _x39 _x40 _x41
theorem c3976 (_x9 : p false 1 4) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x14 : ¬ p false 2 5) (_x10 : p false 1 5) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c576 h _x4 _x3 _x17 _x21 t _x9
  have h1 : ¬ p false 2 3 := fun t => c88 h _x4 _x2 t _x17 _x10 _x9
  have h2 : ¬ p false 3 6 := fun t => c584 h _x4 _x3 t _x21 _x10 _x9
  have h3 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 _x10 _x17
  exact c1566 h _x7 h1 h3 _x14 _x6 h0 h2 _x20
theorem c3977 (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x7 : ¬ p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 5 := fun t => c751 h t h0 _x33 _x39 _x41 _x40
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 1 3 := fun t => c773 h t h0 h4 _x40 _x41 _x39
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c556 h _x4 _x3 h6 h2 _x21 t
  have h8 : ¬ p false 2 6 := fun t => c344 h _x3 _x2 t _x21 h2 h6
  have h9 : ¬ p true 3 5 := fun t => c3975 h t h4 _x33 _x40 h0 _x34 _x39 _x41 h3
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c3976 h t h10 h7 _x14 h2 _x7 _x21 _x6 _x4 _x3 _x2
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c843 h t h12 _x40 h4 _x33 _x39
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c560 h _x4 _x3 h6 h14 _x21 t
  exact c3303 h _x21 h11 _x14 h7 h15 h8 h6 h14 _x7 _x5 _x4 _x2
theorem c3978 (_x38 : p true 3 5) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 1 6 := fun t => c759 h t _x28 _x34 _x40 _x38 _x39
  have h1 : ¬ p true 2 5 := fun t => c3975 h _x38 t _x33 _x40 _x28 _x34 _x39 _x41 _x27
  exact c3773 h h0 _x41 _x42 h1 _x28 _x4 _x3 _x2 _x1
theorem c3979 (_x35 : p true 2 5) (_x14 : p false 2 5) (_x10 : p false 1 5) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 3 := fun t => c773 h t _x28 _x35 _x40 _x41 _x39
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 _x14 _x21 t h1
  have h3 : ¬ p false 3 4 := fun t => c98 h _x4 _x2 _x14 _x10 h1 t
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  exact c771 h h4 _x28 _x35 _x40 h5 _x39
theorem c3980 (_x8 : p false 1 3) (_x32 : p true 1 6) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x14 : p false 2 5) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 _x14 h0 _x8 t
  have h4 : ¬ p false 2 6 := fun t => c344 h _x3 _x2 t h2 h1 _x8
  have h5 : ¬ p false 3 4 := fun t => c98 h _x4 _x2 _x14 h1 _x8 t
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  exact c3783 h _x31 _x38 _x28 h8 _x34 h7 h6 _x39 _x33 _x32 _x42 _x35
theorem c3981 (_x33 : p true 2 3) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3974 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 1 5 := fun t => c751 h t h1 _x33 _x39 _x41 _x40
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c3977 h t _x33 _x40 h0 _x34 _x39 _x41 h2 h3 _x5 _x4 _x3 _x2)
  have h8 : ¬ p true 3 5 := fun t => c3978 h t _x33 _x40 h1 _x34 _x39 _x41 _x42 h4 _x4 _x3 _x2 _x1
  have h9 : ¬ p true 2 5 := fun t => c3979 h t h7 h6 _x40 h1 _x39 _x41 h2 _x4 _x3 _x2
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c3773 h t _x41 _x42 h9 h1 _x4 _x3 _x2 _x1)
  have h11 : ¬ p false 1 3 := fun t => c3980 h t h10 h9 h8 h7 h5 _x33 h1 _x34 _x39 _x42 _x4 _x3 _x2
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c155 h h4 t h12 _x33 _x34 _x41
  have h14 : ¬ p true 0 3 := fun t => c227 h h4 t h12 h1 _x34 _x41
  have h15 : ¬ p true 1 4 := fun t => c3815 h h5 _x39 _x34 _x33 t h12 h10 _x41 _x42 h9 h1
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c3178 h t h13 h14 _x42 _x33 h8 h10 h5 _x34 h9 h12)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : ¬ p true 3 4 := fun t => c215 h h4 h16 _x34 t h12 h10
  have h19 : ¬ p false 3 4 := fun t => c3804 h t _x39 _x34 h17 _x41 h7 h1 _x3 _x2 _x1
  exact c16 h h19 h18
theorem c3982 (_x14 : ¬ p false 2 5) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 3 := fun t => c3981 h t _x40 _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3974 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 0 1 := fun t => c387 h h6 t h3 h7 _x40 _x41
  have h9 : ¬ p true 1 3 := fun t => c773 h t h3 h7 _x40 _x41 _x39
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c3623 h h10 _x42 t h7 h2 _x5 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 1 6 := fun t => c324 h _x5 _x2 h1 h10 t h4
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c501 h h6 t _x40 _x34 h3 h13
  have h15 : ¬ p true 3 5 := fun t => c759 h h13 h3 _x34 _x40 t _x39
  have h16 : ¬ p true 3 4 := fun t => c771 h h13 h3 h7 _x40 t _x39
  have h17 : ¬ p true 0 4 := fun t => c485 h h6 t _x40 h7 h3 h13
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c1011 h h8 t h17 h14 h9 h0 h16 h15)
  have h20 : ¬ p true 1 5 := fun t => c3437 h h8 t _x41 _x40 h0 h9 h16 h15 h13 _x34 h11 h7 h3
  have h21 : ¬ p false 4 6 := fun t => c628 h _x4 _x2 h1 h18 h4 t
  have h22 : ¬ p true 1 4 := fun t => c455 h h6 h19 h7 _x40 t h13
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h24 : ¬ p false 1 4 := fun t => c3976 h t h18 h21 _x14 h23 h2 h4 h5 _x4 _x3 _x2
  exact c9 h h24 h22
theorem c3983 (_x35 : p true 2 5) (_x32 : p true 1 6) (_x14 : p false 2 5) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 3 5 := fun t => c759 h _x32 _x28 _x34 _x40 t _x39
  have h1 : ¬ p true 0 5 := fun t => c501 h _x27 t _x40 _x34 _x28 _x32
  have h2 : ¬ p true 0 1 := fun t => c387 h _x27 t _x28 _x35 _x40 _x41
  have h3 : ¬ p true 1 3 := fun t => c773 h t _x28 _x35 _x40 _x41 _x39
  have h4 : ¬ p false 1 5 := fun t => c3979 h _x35 _x14 t _x40 _x28 _x39 _x41 _x21 _x4 _x3 _x2
  have h5 : ¬ p true 3 4 := fun t => c771 h _x32 _x28 _x35 _x40 t _x39
  have h6 : ¬ p true 0 4 := fun t => c485 h _x27 t _x40 _x35 _x28 _x32
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c1011 h h2 t h6 h1 h3 _x33 h5 h0)
  exact c447 h _x27 h8 _x34 _x40 h7 _x32
theorem c3984 (_x29 : ¬ p true 1 3) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : ¬ p true 3 5 := fun t => c759 h h0 _x28 _x34 _x40 t _x39
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 0 5 := fun t => c501 h h3 t _x40 _x34 _x28 h0
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 1 4 := fun t => c102 h _x4 _x2 _x14 h2 h6 t
  have h8 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 h6 t _x21 _x14
  have h9 : ¬ p false 2 6 := fun t => c276 h _x5 _x1 h6 h5 t _x21
  have h10 : ¬ p false 4 5 := fun t => c36 h _x4 _x1 h6 h5 _x14 t
  have h11 : ¬ p false 2 4 := fun t => c42 h _x4 _x1 h6 h2 _x14 t
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c1816 h h7 h11 t h10 _x6 _x11 h9 h8)
  have h14 : ¬ p false 1 5 := fun t => c58 h _x4 _x1 t _x14 h5 h13
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c447 h h3 t _x34 _x40 h15 h0
  have h17 : ¬ p true 3 4 := fun t => c779 h h15 _x28 h12 _x39 t _x40
  have h18 : ¬ p true 0 4 := fun t => c483 h h3 t _x40 h15 _x28 h12
  exact c3051 h h4 h18 h16 h17 _x33 h15 h1 _x34 _x29 h12 _x40
theorem c3985 (_x10 : p false 1 5) (_x29 : p true 1 3) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t h1 _x14 _x12
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 1 4 := fun t => c88 h _x4 _x2 _x12 h0 _x10 t
  have h5 : ¬ p false 3 4 := fun t => c58 h _x4 _x1 _x10 _x14 _x12 t
  have h6 : ¬ p false 2 6 := fun t => c294 h _x3 _x1 _x10 h1 t _x12
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  exact c3845 h h9 _x34 _x28 _x35 _x38 _x39 h8 h7 _x29 h3 _x41 _x42
theorem c3986 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3974 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c3981 h t _x40 _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c3982 h t _x40 _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t h2 h7 h6
  have h9 : ¬ p false 4 6 := fun t => c676 h _x4 _x3 h6 h7 h2 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : ¬ p true 3 5 := fun t => c759 h h10 h1 _x34 _x40 t _x39
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p true 2 5 := fun t => c3983 h t h10 h7 h5 _x40 h1 _x34 _x39 _x41 h2 h4 _x4 _x3 _x2
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c3984 h t h8 h7 h5 _x40 h1 _x34 _x39 h2 h3 _x5 _x4 _x2 _x1)
  have h15 : ¬ p false 1 5 := fun t => c3985 h t h14 h13 h11 h7 h6 h1 _x34 _x39 _x41 _x42 _x4 _x3 _x2 _x1
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c819 h h16 h14 _x39 t _x34 _x40
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 1 3 := fun t => c280 h _x2 _x1 t h12 h2 h18
  have h20 : ¬ p false 2 4 := fun t => c696 h _x4 _x3 h12 h2 h18 t
  have h21 : ¬ p false 3 4 := fun t => c666 h _x4 _x2 h18 h2 h12 t
  have h22 : ¬ p false 4 5 := fun t => c680 h _x4 _x3 h6 h18 h2 t
  exact c1262 h h0 h19 h15 h8 h20 h21 h22 h9
theorem c3987 (_x11 : p false 1 6) (_x9 : p false 1 4) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 4 := fun t => c444 h _x5 _x2 t _x9 _x11 _x21
  have h1 : ¬ p false 1 3 := fun t => c560 h _x4 _x3 t _x11 _x21 _x19
  have h2 : ¬ p false 3 5 := fun t => c576 h _x4 _x3 t _x21 _x11 _x9
  have h3 : ¬ p false 3 4 := fun t => c548 h _x3 _x1 _x11 _x21 _x19 t
  exact c3319 h _x10 h1 h3 h2 _x14 h0 _x9 _x21 _x7 _x4 _x3 _x2
theorem c3988 (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h3 : ¬ p true 1 5 := fun t => c763 h t h1 _x34 _x41 _x39 _x38
  have h4 : ¬ p true 1 4 := fun t => c769 h t h1 h0 _x38 _x39 _x41
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : ¬ p false 3 6 := fun t => c584 h _x4 _x3 t _x21 h5 h6
  have h8 : ¬ p false 1 6 := fun t => c3987 h t h6 h5 _x14 _x19 _x7 _x21 _x5 _x4 _x3 _x2 _x1
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c767 h h9 h1 h0 _x38 t _x41
  have h11 : ¬ p true 1 3 := fun t => c811 h h9 t _x38 h0 _x34 _x41
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h14 : ¬ p false 4 6 := fun t => c536 h _x3 _x1 h5 _x21 t h12
  have h15 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 h5 _x19 h12 t
  have h16 : ¬ p false 2 4 := fun t => c94 h _x5 _x2 t h12 h13 h5
  exact c1566 h _x7 h15 h16 _x14 h2 h8 h7 h14
theorem c3989 (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p false 1 2 := fun t => c3974 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : ¬ p true 4 5 := fun t => c3986 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p true 3 5 := fun t => c3988 h t _x14 h3 h1 _x34 _x39 _x41 h0 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h9 : ¬ p false 1 3 := fun t => c560 h _x4 _x3 t h8 h0 h3
  have h10 : ¬ p false 1 4 := fun t => c576 h _x4 _x3 h5 h0 h8 t
  have h11 : ¬ p false 3 4 := fun t => c546 h _x4 _x1 h8 h0 h5 t
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : ¬ p true 1 5 := fun t => c823 h t h12 _x39 _x41 _x34 h6
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c3662 h _x32 h12 _x42 t h6 h7 _x5 _x4 _x3 _x2 _x1)
  exact c3347 h h15 _x39 h7 _x41 h2 _x33 h14 h13 _x42 h4 h12 _x34 h16
theorem c3990 (_x8 : p false 1 3) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 3 := fun t => c84 h _x4 _x2 t _x8 _x10 _x19
  have h1 : ¬ p false 1 6 := fun t => c560 h _x4 _x3 _x8 t _x21 _x19
  have h2 : ¬ p false 3 6 := fun t => c512 h _x4 _x1 _x8 t _x21 _x19
  have h3 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t _x19 _x10 _x8
  have h4 : ¬ p false 4 6 := fun t => c556 h _x4 _x3 _x8 _x10 _x21 t
  exact c1566 h _x7 h0 h3 _x14 _x6 h1 h2 h4
theorem c3991 (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x7 : ¬ p false 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h6 : ¬ p false 1 3 := fun t => c3990 h t h5 _x14 h1 _x7 h3 _x6 _x4 _x3 _x2 _x1
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : ¬ p true 0 1 := fun t => c155 h h4 t h7 _x33 _x34 _x41
  have h9 : ¬ p true 1 4 := fun t => c3665 h h8 _x40 _x39 t _x33 _x31 _x34 _x38 _x41 _x32 h7 _x42 h2
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c524 h _x3 _x1 h10 t h3 h0
  exact c3976 h h10 h0 h11 _x14 h5 _x7 h3 _x6 _x4 _x3 _x2
theorem c3992 (_x14 : ¬ p false 2 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c3986 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3974 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 3 5 := fun t => c3988 h t _x14 h1 h2 _x34 _x39 _x41 h3 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c3989 h t _x14 _x33 _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c3991 h t h8 h6 _x14 _x33 h0 h2 _x34 _x39 _x41 _x42 h4 _x4 _x3 _x2 _x1)
  have h10 : ¬ p true 3 4 := fun t => c851 h h8 h9 h5 _x33 t _x41
  have h11 : ¬ p true 1 4 := fun t => c849 h h9 t _x41 _x39 _x33 h5
  have h12 : ¬ p true 1 3 := fun t => c823 h h9 t _x39 _x41 _x34 h5
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h16 : ¬ p false 1 6 := fun t => c564 h _x5 _x3 h13 h14 t h3
  have h17 : ¬ p false 4 6 := fun t => c504 h _x5 _x1 h15 h13 t h3
  have h18 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 h14 h15 t h3
  have h19 : ¬ p false 2 4 := fun t => c90 h _x5 _x2 t h14 h15 h7
  have h20 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 h14 h1 h7 t
  exact c1566 h h2 h20 h19 _x14 h4 h16 h18 h17
theorem c3993 (_x8 : p false 1 3) (_x10 : p false 1 5) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x19 : p false 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 _x14 h0 t _x8
  have h2 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 _x14 _x19 t _x8
  have h3 : ¬ p false 2 6 := fun t => c344 h _x3 _x2 t h0 _x10 _x8
  have h4 : ¬ p false 3 4 := fun t => c98 h _x4 _x2 _x14 _x10 _x8 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h9 : ¬ p true 2 5 := fun t => c831 h h5 h6 _x34 t _x38 _x39
  exact c3854 h _x34 h7 _x38 _x39 h5 h8 _x33 h6 _x42 h9 _x28
theorem c3994 (_x32 : ¬ p true 1 6) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c3773 h _x32 _x41 _x42 t _x28 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 1 4 := fun t => c456 h _x4 _x2 _x14 h0 h1 t
  have h4 : ¬ p true 1 4 := fun t => c769 h t _x28 h2 _x38 _x39 _x41
  exact c9 h h3 h4
theorem c3995 (_x38 : p true 3 5) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : ¬ p true 1 5 := fun t => c763 h t _x28 _x34 _x41 _x39 _x38
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : ¬ p false 1 3 := fun t => c3993 h t h2 _x38 _x14 _x33 h0 _x28 _x34 _x39 _x42 _x4 _x3 _x2
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c155 h _x27 t h4 _x33 _x34 _x41
  have h6 : ¬ p true 0 3 := fun t => c227 h _x27 t h4 _x28 _x34 _x41
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c3994 h t _x38 _x14 _x28 _x39 _x41 _x42 _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 2 5 := fun t => c811 h h7 h4 _x38 t _x34 _x41
  have h9 : ¬ p true 1 4 := fun t => c3814 h _x38 _x39 _x34 _x33 t h4 h7 _x41 _x42 h8 _x28
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c3833 h t h5 h6 _x34 _x40 h1 _x39 h4 _x42 h8 _x28)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h12 : ¬ p true 3 4 := fun t => c215 h _x27 h10 _x34 t h4 h7
  have h13 : ¬ p false 3 4 := fun t => c3804 h t _x39 _x34 h11 _x41 _x14 _x28 _x3 _x2 _x1
  exact c16 h h13 h12
theorem c3996 (_x32 : ¬ p true 1 6) (_x38 : ¬ p true 3 5) (_x14 : p false 2 5) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c3773 h _x32 _x41 _x42 t h0 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 3 := fun t => c336 h _x3 _x2 _x14 h1 h2 t
  have h5 : ¬ p false 2 6 := fun t => c420 h _x4 _x1 h2 t _x14 _x19
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  exact c3348 h _x42 _x38 h6 _x32 _x34 h7 h3 _x7 _x4 _x3 _x2 _x1
theorem c3997 (_x8 : p false 1 3) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 _x14 h1 t _x8
  have h4 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 _x8 t h1 _x14
  have h5 : ¬ p false 2 6 := fun t => c280 h _x2 _x1 _x8 h0 h2 t
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h9 : ¬ p true 0 1 := fun t => c167 h _x27 t h6 _x34 _x33 _x39
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c3788 h h7 _x34 _x28 h8 h6 _x39 _x33 _x32 _x41 _x42 t)
  have h11 : ¬ p true 1 5 := fun t => c853 h _x32 t h10 _x34 h7 _x39
  exact c3360 h h9 _x33 _x40 h11 _x39 h7 h6 _x38 _x42 _x32 _x34 h8 _x28
theorem c3998 (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c3997 h t _x32 _x38 _x14 _x33 _x40 _x28 _x34 _x39 _x41 _x42 _x27 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p true 0 4 := fun t => c255 h _x27 t _x34 _x28 h1 _x39
  have h3 : ¬ p true 0 3 := fun t => c227 h _x27 t h1 _x28 _x34 _x41
  have h4 : ¬ p true 0 1 := fun t => c155 h _x27 t h1 _x33 _x34 _x41
  have h5 : ¬ p true 1 4 := fun t => c3665 h h4 _x40 _x39 t _x33 _x31 _x34 _x38 _x41 _x32 h1 _x42 _x28
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c1108 h h4 t h3 h2 _x31 _x38 _x40 _x42)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h8 : ¬ p true 3 4 := fun t => c215 h _x27 h6 _x34 t h1 _x32
  have h9 : ¬ p false 3 4 := fun t => c3804 h t _x39 _x34 h7 _x41 _x14 _x28 _x3 _x2 _x1
  exact c16 h h9 h8
theorem c3999 (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x1 : p false 0 1) (_x14 : p false 2 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 3 := fun t => c3997 h t _x32 _x38 _x14 _x33 _x40 _x28 _x34 _x39 _x41 _x42 _x27 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p true 0 1 := fun t => c155 h _x27 t h1 _x33 _x34 _x41
  have h3 : ¬ p true 0 3 := fun t => c227 h _x27 t h1 _x28 _x34 _x41
  have h4 : ¬ p true 0 4 := fun t => c255 h _x27 t _x34 _x28 h1 _x39
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c3998 h t _x32 _x38 _x14 _x33 _x40 _x28 _x34 _x39 _x41 _x42 _x27 _x3 _x2 _x1)
  have h6 : ¬ p true 2 5 := fun t => c823 h h5 h1 _x39 _x41 _x34 t
  have h7 : ¬ p true 3 4 := fun t => c3210 h h2 h4 h3 _x42 _x38 _x34 t _x32 _x40 h6 h1
  have h8 : ¬ p true 1 4 := fun t => c3829 h h2 h3 _x40 _x38 _x39 _x33 t h1 _x32 _x41 _x42 h6 _x28
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  exact c3804 h h9 _x39 _x34 h10 _x41 _x14 _x28 _x3 _x2 _x1
theorem c4000 (_x33 : p true 2 3) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c3986 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3974 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c3992 h t _x33 _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 3 5 := fun t => c3995 h t h6 _x33 h0 h3 _x34 _x39 _x41 _x42 h5 _x4 _x3 _x2 _x1
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c3996 h t h7 h6 h1 h2 _x34 _x41 _x42 _x4 _x3 _x2 _x1)
  exact c3999 h h8 h7 _x1 h6 _x33 h0 h3 _x34 _x39 _x41 _x42 h5 _x3 _x2
theorem c4001 (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x35 : p true 2 5) (_x36 : p true 2 6) (_x33 : ¬ p true 2 3) (_x19 : p false 4 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 1 5 := fun t => c84 h _x4 _x2 h0 h1 t _x19
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  have h4 : ¬ p true 3 4 := fun t => c853 h _x32 h3 _x35 _x34 t _x39
  have h5 : ¬ p true 0 1 := fun t => c407 h _x27 t h3 _x35 _x34 _x41
  exact c3366 h h5 _x33 h3 h4 _x41 _x30 _x38 _x29 _x32 _x34 _x36 _x35
theorem c4002 (_x14 : ¬ p false 2 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c3986 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p true 2 3 := fun t => c4000 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p false 2 6 := fun t => c680 h _x4 _x3 h4 t h2 h1
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p false 1 2 := fun t => c3974 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h7 t)
  have h9 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 3 5 := fun t => c3988 h t _x14 h1 h7 _x34 _x39 _x41 h2 _x5 _x4 _x3 _x2 _x1
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c56 h _x2 _x1 t h1 h13 h4
  have h15 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t h2 h13 h4
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c4001 h t h17 h16 h12 h11 h6 h3 h1 _x34 _x39 _x41 h10 _x4 _x2)
  have h19 : ¬ p true 3 4 := fun t => c3381 h _x41 t h12 h18 _x42 h17 _x34 h6 h11 h8 _x2 _x1
  have h20 : ¬ p true 1 5 := fun t => c823 h t h18 _x39 _x41 _x34 h11
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  exact c68 h _x2 _x1 h22 h1 h21 h4
theorem c4003 (_x38 : p true 3 5) (_x37 : p true 3 4) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x14 : p false 2 5) (_x36 : p true 2 6) (_x12 : p false 2 3) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c763 h t _x28 _x34 _x41 _x39 _x38
  have h1 : ¬ p true 2 5 := fun t => c3963 h t _x14 _x32 _x12 _x38 _x34 _x39 _x41 _x5 _x4
  exact c3835 h _x34 _x40 _x28 h0 _x36 _x39 _x37 _x30 _x29 _x32 _x41 _x42 h1
theorem c4004 (_x34 : p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : ¬ p false 1 2 := fun t => c3974 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 4 5 := fun t => c3986 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 2 3 := fun t => c4000 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c680 h _x4 _x3 h7 t h0 h5
  have h9 : ¬ p false 3 6 := fun t => c632 h _x4 _x2 h7 t h0 h5
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c4002 h t _x34 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 1 4 := fun t => c54 h _x3 _x1 t h5 h11 h7
  have h13 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t h0 h11 h7
  have h14 : ¬ p false 4 6 := fun t => c676 h _x4 _x3 h7 h11 h0 t
  have h15 : ¬ p false 1 3 := fun t => c36 h _x4 _x1 t h7 h11 h5
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c1366 h h2 h15 h12 t h1 h8 h9 h14)
  have h20 : ¬ p false 3 4 := fun t => c68 h _x2 _x1 h19 h5 t h7
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : ¬ p true 3 5 := fun t => c4003 h t h21 h18 h17 h16 h11 h10 h7 h4 h3 _x34 _x39 _x41 _x42 _x5 _x4
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c3845 h h10 _x34 h3 t h22 _x39 h21 h16 h18 h17 _x41 _x42)
  exact c3381 h _x41 h21 h22 h18 _x42 h17 _x34 h10 h23 h3 _x2 _x1
theorem c4005 (_x40 : p true 4 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x32 : p true 1 6) (_x7 : p false 1 2) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 1 4 := fun t => c843 h _x32 t _x40 _x35 _x33 _x39
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c2393 h _x33 _x35 _x4 h0 _x27 t _x38 _x39 _x40 _x41
  have h3 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 h1 _x7 t _x21
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h6 : ¬ p true 1 5 := fun t => c861 h _x32 t _x40 h4 _x33 h5
  have h7 : ¬ p true 0 5 := fun t => c731 h _x27 t _x35 _x33 h4 _x41
  exact c3967 h _x35 h4 h6 h7 _x33 _x32 _x40 _x39 _x41 _x27
theorem c4006 (_x33 : p true 2 3) (_x38 : p true 3 5) (_x35 : p true 2 5) (_x7 : p false 1 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h0 _x7 t _x21
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p false 4 6 := fun t => c384 h _x5 _x1 _x7 h0 t _x21
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c4005 h t _x33 _x38 _x35 h2 _x7 _x39 _x41 _x21 h5 _x5 _x4
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c392 h _x4 _x1 _x7 t _x21 h7
  have h9 : ¬ p false 1 3 := fun t => c106 h _x5 _x3 t _x7 h0 h7
  have h10 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h0 h7 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h13 : ¬ p true 1 4 := fun t => c813 h t h12 _x38 _x35 h11 _x41
  have h14 : ¬ p true 0 5 := fun t => c377 h h5 t _x35 _x33 h12 h2
  have h15 : ¬ p true 0 1 := fun t => c279 h h5 t h12 _x38 _x35 h11
  have h16 : ¬ p true 0 2 := fun t => c335 h h5 t _x35 _x38 h12 h2
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h18 : ¬ p false 2 3 := fun t => c114 h _x5 _x3 t _x7 h17 h7
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c1716 h h9 h18 t h10 h4 h1 h8 h3)
  have h20 : ¬ p false 1 5 := fun t => c80 h _x3 _x2 _x7 t h7 h19
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h22 : ¬ p true 3 4 := fun t => c809 h h21 h12 t _x41 h11 _x35
  exact c3484 h h14 h16 h15 h21 h13 h6 _x33 h22 h2 _x34 _x35
theorem c4007 (_x8 : p false 1 3) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 4 5 := fun t => c106 h _x5 _x3 _x8 _x7 _x13 t
  have h1 : ¬ p false 1 5 := fun t => c136 h _x5 _x4 _x13 _x12 _x8 t
  exact c2391 h h0 h1 _x14 _x13 _x20 _x18 _x6 _x8 _x7 _x11 _x3 _x4
theorem c4008 (_x9 : p false 1 4) (_x18 : ¬ p false 3 6) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x20 : ¬ p false 4 6) (_x11 : ¬ p false 1 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 5 := fun t => c46 h _x5 _x1 _x9 _x13 _x12 t
  have h1 : ¬ p false 4 5 := fun t => c114 h _x5 _x3 _x12 _x7 _x9 t
  have h2 : ¬ p false 1 5 := fun t => c118 h _x5 _x3 _x12 _x13 _x9 t
  exact c1864 h h2 _x14 h0 h1 _x6 _x11 _x18 _x20
theorem c4009 (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 4 6 := fun t => c384 h _x5 _x1 _x7 h1 t _x21
  have h3 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h1 _x7 t _x21
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : ¬ p true 2 3 := fun t => c4006 h t _x38 h0 _x7 _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c264 h _x5 _x1 _x7 h6 t _x21
  have h8 : ¬ p false 1 3 := fun t => c4007 h t h7 h6 _x14 h2 h3 _x7 h1 h4 _x5 _x4 _x3
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p false 1 4 := fun t => c4008 h t h7 h6 _x14 h2 h3 _x7 h1 h4 _x5 _x3 _x1
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c813 h h11 h9 _x38 h0 t _x41
  have h13 : ¬ p true 4 5 := fun t => c3097 h _x38 h1 h11 _x39 t _x41 h0 h9 _x7 _x5 _x4 _x3 _x1
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  exact c392 h _x4 _x1 _x7 h14 _x21 h15
theorem c4010 (_x14 : ¬ p false 2 5) (_x7 : p false 1 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h0 _x7 t _x21
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 3 5 := fun t => c4009 h t _x14 _x7 _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 2 6 := fun t => c272 h _x3 _x1 _x7 t _x21 h5
  have h7 : ¬ p false 1 3 := fun t => c134 h _x5 _x4 h0 _x7 t h5
  have h8 : ¬ p false 4 5 := fun t => c28 h _x3 _x1 _x7 h0 t h5
  have h9 : ¬ p false 3 4 := fun t => c26 h _x5 _x1 _x7 h0 t h5
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  exact c807 h h2 h11 h13 h12 h3 h10
theorem c4011 (_x8 : p false 1 3) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x32 : p true 1 6) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c348 h _x5 _x3 _x8 _x7 t _x21
  have h1 : ¬ p false 1 4 := fun t => c110 h _x5 _x3 _x8 t _x13 _x14
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  exact c845 h _x32 h3 _x40 _x38 _x33 h2
theorem c4012 (_x9 : p false 1 4) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 _x13 _x7 t _x21
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h3 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 _x14
  have h4 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 _x9 _x7 t _x21
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c2060 h _x21 t h2 h0 _x1 _x5 _x2 _x13 _x9 _x7 _x4 _x14)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h8 : ¬ p false 1 5 := fun t => c120 h _x4 _x3 h5 _x14 t _x9
  have h9 : ¬ p true 1 5 := fun t => c861 h h1 t _x40 h6 _x33 h7
  exact c10 h h8 h9
theorem c4013 (_x33 : p true 2 3) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x7 : p false 1 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4010 h t _x7 _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h1 _x7 t _x21
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 2 5 := fun t => c4005 h _x40 _x33 _x38 t h3 _x7 _x39 _x41 _x21 h5 _x5 _x4
  have h7 : ¬ p true 1 2 := fun t => c747 h h3 t _x33 _x38 _x40 _x41
  have h8 : ¬ p false 1 3 := fun t => c4011 h t _x33 _x40 _x38 h0 h3 _x7 h1 _x21 _x5 _x3
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c605 h h5 t _x40 _x38 h9 h3
  have h11 : ¬ p true 0 1 := fun t => c507 h h5 t h9 _x38 _x40 _x41
  have h12 : ¬ p false 1 4 := fun t => c4012 h t _x33 _x40 h0 _x7 h1 _x21 _x5 _x4 _x3 _x2 _x1
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 0 5 := fun t => c615 h h5 t _x38 h9 h13 _x41
  have h15 : ¬ p true 2 6 := fun t => c845 h h3 h13 _x40 _x38 _x33 t
  have h16 : ¬ p true 0 3 := fun t => c575 h h5 t _x38 _x40 h13 h3
  exact c958 h h11 h16 h10 h14 h7 _x34 h6 h15
theorem c4014 (_x8 : p false 1 3) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h0 _x7 t _x21
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p false 2 6 := fun t => c348 h _x5 _x3 _x8 _x7 t _x21
  have h4 : ¬ p false 3 4 := fun t => c138 h _x5 _x4 t _x8 _x7 _x14
  have h5 : ¬ p false 1 4 := fun t => c110 h _x5 _x3 _x8 t h0 _x14
  have h6 : ¬ p false 1 5 := fun t => c112 h _x4 _x3 _x8 t _x14 h0
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h11 : ¬ p true 0 1 := fun t => c531 h _x27 t h10 _x40 h8 _x39
  have h12 : ¬ p true 0 5 := fun t => c617 h _x27 t _x38 h8 h9 h2
  have h13 : ¬ p true 2 5 := fun t => c839 h h2 h9 h8 _x38 t h7
  have h14 : ¬ p true 1 2 := fun t => c781 h h9 t h7 _x39 _x38 _x40
  have h15 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 h9 h2
  have h16 : ¬ p true 0 4 := fun t => c599 h _x27 t h8 _x38 h10 h2
  exact c961 h h11 h15 h16 h12 h14 _x33 _x34 h13
theorem c4015 (_x35 : p true 2 5) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 _x13 _x7 t _x21
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h2 : ¬ p true 1 4 := fun t => c3097 h _x38 _x13 t _x39 _x40 _x41 _x35 _x29 _x7 _x5 _x4 _x3 _x1
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t h3 _x7 _x14
  have h5 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 h3 _x7 t _x21
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  exact c807 h h1 _x29 h6 _x40 _x35 h7
theorem c4016 (_x9 : p false 1 4) (_x35 : ¬ p true 2 5) (_x29 : p true 1 3) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x7 : p false 1 2) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c507 h _x27 t _x29 _x38 _x40 _x41
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h1 _x7 t _x21
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 _x38 _x29 h3
  have h5 : ¬ p false 3 4 := fun t => c122 h _x5 _x3 t _x9 _x7 _x14
  have h6 : ¬ p false 2 6 := fun t => c468 h _x5 _x4 _x9 _x7 t _x21
  have h7 : ¬ p false 1 5 := fun t => c120 h _x4 _x3 _x12 _x14 t _x9
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h11 : ¬ p true 1 2 := fun t => c785 h _x29 t h9 _x41 _x40 _x38
  exact c2054 h h10 h0 _x27 _x34 h3 h11 _x29 h4 _x35 h9 h8 _x40 _x41
theorem c4017 (_x40 : p true 4 5) (_x38 : p true 3 5) (_x7 : p false 1 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4010 h t _x7 _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h1 _x7 t _x21
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c4013 h t _x40 _x38 _x7 _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 1 3 := fun t => c4014 h t h6 _x40 _x38 h0 _x7 _x34 _x39 _x21 h5 _x5 _x4 _x3
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c605 h h5 t _x40 _x38 h9 h3
  have h11 : ¬ p true 0 1 := fun t => c507 h h5 t h9 _x38 _x40 _x41
  have h12 : ¬ p true 2 5 := fun t => c4015 h t h9 _x40 _x38 h0 _x7 h1 _x39 _x41 _x21 _x5 _x4 _x3 _x1
  have h13 : ¬ p false 1 4 := fun t => c4016 h t h12 h9 h7 _x40 _x38 h0 _x7 _x34 _x41 _x21 h5 _x5 _x4 _x3
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 0 5 := fun t => c615 h h5 t _x38 h9 h14 _x41
  have h16 : ¬ p true 0 3 := fun t => c575 h h5 t _x38 _x40 h14 h3
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c961 h h11 h16 h10 h15 t h6 _x34 h12)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c957 h h11 h16 h10 h15 h6 _x34 h12 t)
  exact c785 h h9 h17 h18 _x41 _x40 _x38
theorem c4018 (_x38 : p true 3 5) (_x7 : p false 1 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4010 h t _x7 _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h1 _x7 t _x21
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c384 h _x5 _x1 _x7 h1 t _x21
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c4017 h t _x38 _x7 _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c392 h _x4 _x1 _x7 t _x21 h8
  have h10 : ¬ p false 1 3 := fun t => c108 h _x4 _x3 t _x7 h0 h8
  have h11 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h1 h8 t
  have h12 : ¬ p false 3 4 := fun t => c32 h _x3 _x1 _x7 h0 h8 t
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c1716 h h10 t h12 h11 h5 h2 h9 h4)
  have h17 : ¬ p false 1 4 := fun t => c114 h _x5 _x3 h16 _x7 t h8
  have h18 : ¬ p false 1 5 := fun t => c66 h _x3 _x1 t h8 h1 h16
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h21 : ¬ p true 2 5 := fun t => c813 h h19 h14 _x38 t h13 _x41
  have h22 : ¬ p true 0 1 := fun t => c527 h h6 t h20 _x38 h15 _x41
  have h23 : ¬ p true 0 4 := fun t => c599 h h6 t h15 _x38 h20 h3
  have h24 : ¬ p true 2 3 := fun t => c847 h h20 h19 _x41 h13 t _x38
  have h25 : ¬ p true 1 2 := fun t => c783 h h20 t h13 _x41 h15 _x38
  have h26 : ¬ p true 0 3 := fun t => c571 h h6 t _x38 h20 h19 _x41
  exact c3219 h h22 h23 h26 h24 h20 h25 _x34 h15 _x41 h21 h14
theorem c4019 (_x7 : p false 1 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h0 _x7 t _x21
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4010 h t _x7 _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p true 3 5 := fun t => c4018 h t _x7 _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c272 h _x3 _x1 _x7 t _x21 h7
  have h9 : ¬ p false 1 5 := fun t => c126 h _x4 _x3 h7 t _x7 h0
  have h10 : ¬ p false 3 4 := fun t => c30 h _x4 _x1 _x7 h5 h7 t
  have h11 : ¬ p false 1 3 := fun t => c134 h _x5 _x4 h0 _x7 t h7
  have h12 : ¬ p false 4 5 := fun t => c28 h _x3 _x1 _x7 h0 t h7
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h18 : ¬ p true 2 5 := fun t => c809 h h14 h16 h15 _x41 h13 t
  have h19 : ¬ p true 0 4 := fun t => c603 h h2 t h17 h14 h16 _x39
  have h20 : ¬ p true 1 2 := fun t => c779 h h14 t h13 _x39 h15 h17
  have h21 : ¬ p true 0 1 := fun t => c531 h h2 t h14 h17 h15 _x39
  exact c2054 h h14 h21 h2 _x34 h4 h20 h16 h19 h18 h13 h15 h17 _x41
theorem c4020 (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 1 4 := fun t => c769 h t _x28 h1 _x38 _x39 _x41
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c747 h h0 _x28 t _x38 _x40 _x41
  have h5 : ¬ p true 1 3 := fun t => c773 h t _x28 h1 _x40 _x41 _x39
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h8 : ¬ p false 4 6 := fun t => c672 h _x5 _x3 h6 _x13 t _x21
  have h9 : ¬ p false 3 5 := fun t => c46 h _x5 _x1 h3 _x13 h6 t
  have h10 : ¬ p false 1 5 := fun t => c118 h _x5 _x3 h6 _x13 h3 t
  have h11 : ¬ p false 4 5 := fun t => c34 h _x5 _x1 h7 h6 _x13 t
  exact c1864 h h10 _x14 h9 h11 _x6 _x11 _x18 h8
theorem c4021 (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x30 : ¬ p true 1 4) (_x22 : ¬ p true 0 1) (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x34 : ¬ p true 2 4) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 0 5 := fun t => c381 h h3 t _x38 _x33 h2 _x32
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c3542 h h4 t _x22 _x40 _x30 _x37 _x32 _x38 _x34 h1 h2)
  have h6 : ¬ p true 1 3 := fun t => c335 h h3 h5 h1 _x38 t _x32
  have h7 : ¬ p true 1 5 := fun t => c327 h h3 h5 _x33 _x38 t _x32
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  exact c3990 h h8 h9 _x14 h0 _x7 _x21 _x6 _x4 _x3 _x2 _x1
theorem c4022 (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 1 2 := fun t => c4019 h t _x34 _x39 _x41 _x21 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c267 h h5 t h2 h0 _x38 _x39
  have h7 : ¬ p true 1 4 := fun t => c769 h t h2 h0 _x38 _x39 _x41
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c444 h _x5 _x2 h3 h8 t _x21
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c365 h h5 t _x38 h0 h2 h10
  have h12 : ¬ p true 3 4 := fun t => c767 h h10 h2 h0 _x38 t _x41
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c636 h _x5 _x2 h3 h13 t _x21
  have h15 : ¬ p true 4 5 := fun t => c4020 h t h14 h9 _x38 _x14 h2 h3 _x39 _x41 _x21 h4 _x5 _x3 _x1
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p true 2 3 := fun t => c4021 h t h15 h12 h10 h7 h6 _x38 _x14 h1 _x34 _x21 h4 _x4 _x3 _x2 _x1
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c118 h _x5 _x3 h18 h3 h8 t
  have h20 : ¬ p false 1 3 := fun t => c34 h _x5 _x1 t h18 h3 h16
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : p true 1 3 := Classical.byContradiction (fun t => c8 h h20 t)
  have h23 : ¬ p true 0 2 := fun t => c331 h h5 t h0 h21 h22 _x39
  have h24 : ¬ p true 0 5 := fun t => c375 h h5 t h0 h2 h22 _x39
  exact c1061 h h6 h23 h11 h24 h7 _x34 h12 h15
theorem c4023 (_x40 : p true 4 5) (_x38 : ¬ p true 3 5) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 h0 _x21 t _x13
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 0 1 := fun t => c387 h _x27 t h3 _x35 _x40 _x41
  have h5 : ¬ p true 1 3 := fun t => c773 h t h3 _x35 _x40 _x41 _x39
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c3467 h t h6 _x21 _x13 _x7 _x5 _x4 _x3 _x2
  have h8 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 _x13 t h6 h0
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : ¬ p true 0 4 := fun t => c485 h _x27 t _x40 _x35 h3 h9
  have h12 : ¬ p true 3 4 := fun t => c771 h h9 h3 _x35 _x40 t _x39
  have h13 : ¬ p true 0 5 := fun t => c499 h _x27 t _x40 h10 h3 h2
  have h14 : ¬ p true 2 3 := fun t => c843 h h9 h10 _x40 _x35 t _x39
  have h15 : ¬ p true 0 2 := fun t => c455 h _x27 t _x35 _x40 h10 h9
  exact c1011 h h4 h15 h11 h13 h5 h14 h12 _x38
theorem c4024 (_x31 : p true 1 5) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c809 h _x31 _x29 t _x41 _x36 _x35
  have h1 : ¬ p true 0 3 := fun t => c359 h _x27 t _x33 _x35 _x31 _x32
  have h2 : ¬ p true 0 2 := fun t => c331 h _x27 t _x35 _x31 _x29 _x39
  have h3 : ¬ p true 1 4 := fun t => c849 h _x31 t _x41 _x39 _x33 _x35
  have h4 : ¬ p true 0 1 := fun t => c287 h _x27 t _x31 _x35 _x33 _x39
  exact c1061 h h4 h2 h1 _x26 h3 _x34 h0 _x40
theorem c4025 (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 1 3 := fun t => c44 h _x2 _x1 t h3 h5 h4
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c375 h h1 t h2 h0 h7 _x39
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : ¬ p false 1 6 := fun t => c428 h _x2 _x1 t h9 h5 h4
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 h3 h9 t h4
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p false 4 6 := fun t => c644 h _x3 _x2 h4 t h9 h3
  have h15 : ¬ p true 1 5 := fun t => c4024 h t _x33 h8 h7 h11 _x40 h13 h2 _x34 _x39 _x41 h1
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c3976 h t h3 h14 _x14 h16 _x7 h9 _x6 _x4 _x3 _x2
  have h18 : ¬ p false 3 4 := fun t => c64 h _x2 _x1 h16 h3 t h4
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  exact c3584 h _x39 _x40 h0 h11 h19 h15 h7 _x33 _x41 h20 _x42 _x38 h13
theorem c4026 (_x14 : ¬ p false 2 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 2 4 := fun t => c4004 h t _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : ¬ p false 1 2 := fun t => c4019 h t h1 _x39 _x41 h0 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : ¬ p true 3 5 := fun t => c4022 h t _x14 h1 _x39 _x41 h0 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p false 4 6 := fun t => c644 h _x3 _x2 h3 t h0 h8
  have h10 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 h8 h0 t h3
  have h11 : ¬ p true 4 5 := fun t => c4023 h t h7 h6 h2 h3 _x39 _x41 h0 h5 _x5 _x4 _x3 _x2
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c640 h _x3 _x2 h3 h12 h0 t
  have h14 : ¬ p false 1 3 := fun t => c44 h _x2 _x1 t h8 h12 h3
  have h15 : ¬ p true 2 3 := fun t => c4025 h t h11 h7 _x14 h2 h1 _x39 _x41 _x42 h4 _x4 _x3 _x2 _x1
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c46 h _x5 _x1 t h3 h16 h8
  have h18 : ¬ p false 1 5 := fun t => c66 h _x3 _x1 t h12 h3 h16
  exact c1366 h h2 h14 h17 h18 h4 h10 h13 h9
theorem c4027 (_x35 : p true 2 5) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x5 : p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c769 h t _x28 _x35 _x38 _x39 _x41
  have h1 : ¬ p true 1 3 := fun t => c773 h t _x28 _x35 _x40 _x41 _x39
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  exact c110 h _x5 _x3 h3 h2 _x13 _x14
theorem c4028 (_x8 : p false 1 3) (_x12 : p false 2 3) (_x40 : p true 4 5) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 4 := fun t => c110 h _x5 _x3 _x8 t _x13 _x14
  have h1 : ¬ p false 2 6 := fun t => c276 h _x5 _x1 _x8 _x12 t _x21
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c781 h h2 _x28 h3 _x39 _x38 _x40
theorem c4029 (_x40 : p true 4 5) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p false 1 6 := fun t => c426 h _x4 _x1 t _x21 _x14 h0
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p true 2 3 := fun t => c747 h h2 _x28 t _x38 _x40 _x41
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 2 5 := fun t => c4027 h t _x40 _x38 _x14 _x28 h0 _x39 _x41 _x5 _x3
  have h6 : ¬ p false 1 3 := fun t => c4028 h t h4 _x40 _x38 _x14 _x28 h0 _x39 _x21 _x5 _x3 _x1
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c785 h h7 _x28 t _x41 _x40 _x38
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c294 h _x3 _x1 t _x21 h9 h4
  have h11 : ¬ p false 3 4 := fun t => c716 h _x5 _x4 t h4 h9 _x21
  have h12 : ¬ p false 1 4 := fun t => c396 h _x5 _x1 t h0 h9 _x21
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  exact c3247 h _x38 h2 h7 _x39 h14 h13 _x34 h15 _x40 h8 _x41 h5
theorem c4030 (_x8 : p false 1 3) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x13 : p false 2 4) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 3 := fun t => c36 h _x4 _x1 _x8 t _x14 _x19
  have h1 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 _x14 _x19 t _x8
  have h2 : ¬ p false 3 5 := fun t => c44 h _x2 _x1 _x8 t _x19 _x13
  have h3 : ¬ p false 3 4 := fun t => c40 h _x2 _x1 _x8 t _x19 _x14
  have h4 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 _x13 _x19 t _x8
  exact c1212 h _x7 h1 h4 _x11 h0 h3 h2 _x18
theorem c4031 (_x9 : p false 1 4) (_x33 : p true 2 3) (_x8 : ¬ p false 1 3) (_x40 : ¬ p true 4 5) (_x38 : p true 3 5) (_x11 : ¬ p false 1 6) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x41 : p true 4 6) (_x21 : p false 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 0 5 := fun t => c381 h h0 t _x38 _x33 _x28 h1
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 4 6 := fun t => c404 h _x2 _x1 _x9 t _x21 _x14
  have h6 : ¬ p false 2 6 := fun t => c396 h _x5 _x1 _x9 h4 t _x21
  have h7 : ¬ p false 3 5 := fun t => c48 h _x3 _x1 _x9 h4 _x14 t
  have h8 : ¬ p false 2 3 := fun t => c54 h _x3 _x1 _x9 h3 _x14 t
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c1716 h _x8 h8 t h7 _x6 _x11 h6 h5)
  have h11 : ¬ p false 1 5 := fun t => c60 h _x3 _x1 t _x14 h4 h10
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c847 h h12 t _x41 h9 _x33 _x38
  have h14 : ¬ p true 3 4 := fun t => c783 h h12 _x28 h9 _x41 t _x38
  have h15 : ¬ p true 0 2 := fun t => c327 h h0 t _x33 _x38 h12 h1
  have h16 : ¬ p true 0 1 := fun t => c291 h h0 t h12 _x38 _x33 h9
  exact c3528 h h2 h15 h16 _x40 h13 h12 h14 _x38 _x34 h9 _x28
theorem c4032 (_x10 : p false 1 5) (_x30 : p true 1 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 5 := fun t => c769 h _x30 _x28 t _x38 _x39 _x41
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 1 6 := fun t => c426 h _x4 _x1 t h1 _x14 _x13
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h4 : ¬ p false 2 6 := fun t => c414 h _x4 _x1 _x10 h1 t _x13
  have h5 : ¬ p false 3 4 := fun t => c60 h _x3 _x1 _x10 _x14 _x13 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  exact c3823 h h6 _x38 h7 _x39 _x33 _x30 _x29 h3 _x41 _x42 h0 _x28
theorem c4033 (_x33 : p true 2 3) (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4004 h t _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 1 2 := fun t => c4019 h t h0 _x39 _x41 h2 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c4026 h t _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 3 6 := fun t => c704 h _x4 _x3 t h2 h4 h1
  have h6 : ¬ p false 1 6 := fun t => c426 h _x4 _x1 t h2 h4 h1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h8 : ¬ p true 4 5 := fun t => c4029 h t _x38 h4 h7 h0 _x39 _x41 h2 _x5 _x4 _x3 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 1 3 := fun t => c4030 h t h9 h6 h5 h4 h3 h1 _x4 _x3 _x2 _x1
  have h11 : p true 1 3 := Classical.byContradiction (fun t => c8 h h10 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h13 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h14 : ¬ p false 1 4 := fun t => c4031 h t _x33 h10 h8 _x38 h6 h4 h7 h0 _x41 h2 h13 _x5 _x3 _x2 _x1
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c769 h h15 h7 t _x38 _x39 _x41
  have h17 : ¬ p false 4 6 := fun t => c3858 h _x39 h12 t _x42 h16 h3 _x4 _x3 _x2 _x1
  have h18 : ¬ p false 1 5 := fun t => c4032 h t h15 _x33 h11 _x38 h4 h7 h1 _x39 _x41 _x42 _x4 _x3 _x1
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c1366 h h3 h10 h14 h18 h13 t h5 h17)
  have h20 : ¬ p false 3 5 := fun t => c696 h _x4 _x3 t h2 h19 h1
  have h21 : ¬ p false 2 3 := fun t => c680 h _x4 _x3 t h19 h2 h9
  exact c3684 h h9 h21 h18 h20 h1 h2 h19 h3 _x5 _x3 _x2 _x1
theorem c4034 (_x38 : p true 3 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 2 4 := fun t => c4004 h t _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4026 h t _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 6 := fun t => c426 h _x4 _x1 t h0 h3 h2
  have h5 : ¬ p false 3 6 := fun t => c704 h _x4 _x3 t h0 h3 h2
  have h6 : ¬ p false 1 2 := fun t => c4019 h t h1 _x39 _x41 h0 _x5 _x4 _x3 _x2 _x1
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h8 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h9 : ¬ p true 4 5 := fun t => c4029 h t _x38 h3 h7 h1 _x39 _x41 h0 _x5 _x4 _x3 _x1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c4030 h t h10 h4 h5 h3 h6 h2 _x4 _x3 _x2 _x1
  have h12 : ¬ p true 2 3 := fun t => c4033 h t _x38 _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c672 h _x5 _x3 h13 h2 t h0
  have h15 : ¬ p false 2 6 := fun t => c680 h _x4 _x3 h13 t h0 h10
  have h16 : ¬ p false 1 4 := fun t => c54 h _x3 _x1 t h10 h3 h13
  have h17 : ¬ p false 1 5 := fun t => c66 h _x3 _x1 t h10 h2 h13
  exact c1366 h h6 h11 h16 h17 h8 h15 h5 h14
theorem c4035 (_x33 : p true 2 3) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x38 : ¬ p true 3 5) (_x28 : p true 1 2) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c3830 h _x36 _x38 _x28 _x37 _x39 _x33 _x30 _x29 _x32 _x41 _x42 t)
  have h1 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t h0 _x36
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c3584 h _x39 h1 _x28 _x32 _x30 t _x29 _x33 _x41 _x37 _x42 _x38 _x36)
  exact c809 h h2 _x29 _x37 _x41 _x36 h0
theorem c4036 (_x39 : p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : ¬ p true 2 4 := fun t => c4004 h t _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : ¬ p false 1 2 := fun t => c4019 h t h2 _x39 _x41 h0 _x5 _x4 _x3 _x2 _x1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c4026 h t _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 3 6 := fun t => c704 h _x4 _x3 t h0 h6 h3
  have h8 : ¬ p false 1 6 := fun t => c426 h _x4 _x1 t h0 h6 h3
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c4034 h t _x39 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c644 h _x3 _x2 h3 t h0 h11
  have h13 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 h11 h0 t h3
  have h14 : ¬ p false 1 4 := fun t => c48 h _x3 _x1 t h3 h6 h11
  have h15 : ¬ p false 1 3 := fun t => c42 h _x4 _x1 t h11 h6 h3
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c1366 h h4 h15 h14 t h1 h13 h7 h12)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h20 : ¬ p false 2 3 := fun t => c62 h _x4 _x1 h17 h11 t h3
  have h21 : ¬ p false 3 4 := fun t => c60 h _x3 _x1 h17 h6 h3 t
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  exact c4035 h h22 h18 h19 h23 _x39 h10 h5 h16 h9 _x41 _x42
theorem c4037 (_x34 : p true 2 4) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x29 : p true 1 3) (_x7 : p false 1 2) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 1 6 := fun t => c811 h t _x29 _x38 _x35 _x34 _x41
  have h2 : ¬ p true 0 1 := fun t => c155 h _x27 t _x29 _x33 _x34 _x41
  have h3 : ¬ p true 0 5 := fun t => c735 h _x27 t _x38 _x33 _x34 _x41
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h5 : ¬ p false 4 5 := fun t => c440 h _x4 _x2 _x7 h4 h0 t
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 h6 _x41
  have h8 : ¬ p true 2 6 := fun t => c799 h _x31 _x29 _x33 t _x41 h6
  exact c3624 h h3 h7 h2 _x39 _x31 h6 _x34 h1 _x29 _x42 h8 _x35
theorem c4038 (_x7 : p false 1 2) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4036 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p false 1 3 := fun t => c312 h _x5 _x2 _x7 t h1 h2
  have h6 : ¬ p false 2 5 := fun t => c268 h _x3 _x1 _x7 t h2 h1
  have h7 : ¬ p false 2 3 := fun t => c264 h _x5 _x1 _x7 t h1 h2
  have h8 : ¬ p false 1 5 := fun t => c316 h _x3 _x2 _x7 t h2 h1
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h13 : ¬ p true 2 4 := fun t => c4037 h t h12 h11 h10 h9 _x7 _x38 h0 _x41 _x42 h4 _x4 _x2
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 h14 t h2 h1
  have h16 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h14 _x7 t h2
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  exact c795 h h18 h9 h11 h10 h17 _x41
theorem c4039 (_x33 : p true 2 3) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 1 2 := fun t => c4038 h t _x38 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 0 1 := fun t => c387 h h4 t h2 h0 _x40 _x41
  have h6 : ¬ p true 0 3 := fun t => c691 h h4 t _x38 h0 _x34 _x41
  have h7 : ¬ p true 3 6 := fun t => c4036 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : ¬ p true 0 5 := fun t => c735 h h4 t _x38 _x33 _x34 _x41
  have h11 : ¬ p true 0 2 := fun t => c627 h h4 t _x33 _x38 _x40 _x41
  have h12 : ¬ p true 1 6 := fun t => c747 h t h2 _x33 _x38 _x40 _x41
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c1155 h h5 h11 h6 h10 h12 t h7 _x42)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : ¬ p true 1 3 := fun t => c785 h t h2 h13 _x41 _x40 _x38
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t h16 h14 h9
  have h18 : ¬ p false 1 4 := fun t => c588 h _x5 _x4 t h16 h8 h9
  have h19 : ¬ p false 4 5 := fun t => c512 h _x4 _x1 h16 h8 h9 t
  have h20 : ¬ p false 3 4 := fun t => c596 h _x5 _x4 t h16 h14 h9
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h22 : ¬ p false 1 5 := fun t => c3290 h t h8 h18 h17 _x14 h20 h19 h9 h16 h1 _x5 _x4 _x3 _x2
  have h23 : ¬ p true 1 5 := fun t => c847 h t h21 _x41 h13 _x33 _x38
  exact c10 h h22 h23
theorem c4040 (_x8 : p false 1 3) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p false 1 2 := fun t => c4038 h t _x38 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p true 3 6 := fun t => c4036 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : ¬ p false 1 5 := fun t => c296 h _x2 _x1 t h4 h6 h7
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c435 h h1 t h3 h9 _x40 _x41
  have h11 : ¬ p true 0 1 := fun t => c387 h h1 t h3 _x35 _x40 _x41
  have h12 : ¬ p false 1 6 := fun t => c324 h _x5 _x2 h7 _x8 t h4
  have h13 : ¬ p false 1 4 := fun t => c588 h _x5 _x4 t _x8 h6 h4
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c3623 h _x8 _x42 t _x35 h2 _x5 _x4 _x3 _x2 _x1)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h17 : ¬ p true 1 3 := fun t => c785 h t h3 h14 _x41 _x40 _x38
  have h18 : ¬ p true 3 4 := fun t => c783 h h9 h3 h14 _x41 t _x38
  exact c3514 h h10 h11 h5 h16 _x41 _x33 h9 h18 h15 h17 h14 _x35 h3
theorem c4041 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 1 2 := fun t => c4038 h t _x38 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : ¬ p true 2 3 := fun t => c4039 h t _x40 _x34 _x14 _x38 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h4 : ¬ p false 1 3 := fun t => c4040 h t h3 _x40 h0 _x38 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c811 h t h5 _x38 h0 _x34 _x41
  have h7 : ¬ p true 2 6 := fun t => c785 h h5 h2 t _x41 _x40 _x38
  exact c3662 h h6 h5 _x42 h7 h0 h2 _x5 _x4 _x3 _x2 _x1
theorem c4042 (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 1 2 := fun t => c4038 h t _x38 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : ¬ p true 3 6 := fun t => c4036 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 4 5 := fun t => c4041 h t _x34 _x14 _x38 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c520 h _x3 _x1 t h9 h5 h4
  have h11 : ¬ p false 1 3 := fun t => c512 h _x4 _x1 t h4 h5 h9
  have h12 : ¬ p false 2 3 := fun t => c632 h _x4 _x2 t h4 h5 h9
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : ¬ p true 0 2 := fun t => c203 h h7 t h15 h14 h13 _x41
  have h17 : ¬ p true 1 6 := fun t => c811 h t h14 _x38 h0 _x34 _x41
  have h18 : ¬ p true 0 1 := fun t => c155 h h7 t h14 h15 _x34 _x41
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c3630 h h16 h18 h3 h13 h15 _x34 _x38 h17 h14 _x42 t h0 h2)
  exact c813 h h13 h14 _x38 h0 h19 _x41
theorem c4043 (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4038 h t _x38 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : ¬ p true 3 6 := fun t => c4036 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 2 4 := fun t => c4042 h t _x14 _x38 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 h9 t h4 h3
  have h11 : ¬ p false 2 3 := fun t => c708 h _x5 _x4 h9 t h3 h4
  have h12 : ¬ p false 3 4 := fun t => c636 h _x5 _x2 h9 t h3 h4
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h16 : ¬ p true 0 3 := fun t => c675 h h6 t h14 h7 h13 _x41
  have h17 : ¬ p true 0 1 := fun t => c387 h h6 t h1 h7 h13 _x41
  have h18 : ¬ p true 0 2 := fun t => c627 h h6 t h14 _x38 h13 _x41
  have h19 : ¬ p true 1 6 := fun t => c747 h t h1 h14 _x38 h13 _x41
  have h20 : ¬ p true 0 5 := fun t => c731 h h6 t h7 h14 h15 _x41
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c1155 h h17 h18 h16 h20 h19 t h2 _x42)
  have h23 : ¬ p false 1 3 := fun t => c3467 h h21 t h4 h9 h0 _x5 _x4 _x3 _x2
  have h24 : ¬ p true 1 3 := fun t => c785 h t h1 h22 _x41 h13 _x38
  exact c8 h h23 h24
theorem c4044 (_x40 : p true 4 5) (_x26 : ¬ p true 0 5) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x38 : p true 3 5) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h3 : ¬ p true 0 2 := fun t => c191 h _x27 t h1 h0 h2 _x41
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p false 2 4 := fun t => c704 h _x4 _x3 h5 h4 _x14 t
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c227 h _x27 t h0 h1 h7 _x41
  have h9 : ¬ p true 0 1 := fun t => c507 h _x27 t h0 _x38 _x40 _x41
  have h10 : ¬ p true 2 6 := fun t => c785 h h0 h1 t _x41 _x40 _x38
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c1155 h h9 h3 h8 _x26 t h10 _x39 _x42)
  have h13 : ¬ p false 1 5 := fun t => c288 h _x3 _x1 t _x14 h11 h5
  have h14 : ¬ p false 4 5 := fun t => c700 h _x4 _x3 h5 h11 _x14 t
  have h15 : ¬ p true 2 3 := fun t => c747 h h12 h1 t _x38 _x40 _x41
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t h4 _x14 h16
  have h18 : ¬ p false 4 6 := fun t => c676 h _x4 _x3 h16 _x14 h4 t
  exact c1262 h _x7 _x8 h13 h17 h6 _x16 h14 h18
theorem c4045 (_x38 : p true 3 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 6 := fun t => c4036 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p false 1 2 := fun t => c4038 h t _x38 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c4043 h t _x38 _x41 _x42 _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p false 2 4 := fun t => c704 h _x4 _x3 h1 h2 h7 t
  have h9 : ¬ p false 1 3 := fun t => c284 h _x2 _x1 t h1 h2 h7
  have h10 : ¬ p false 3 4 := fun t => c654 h _x4 _x2 h7 h2 h1 t
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h12 : ¬ p false 1 4 := fun t => c3806 h h1 h8 t h9 h2 h7 h5 _x4 _x3 _x2 _x1
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h15 : ¬ p true 0 3 := fun t => c227 h h4 t h13 h6 h11 _x41
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h17 : ¬ p true 0 2 := fun t => c191 h h4 t h6 h13 h14 _x41
  have h18 : ¬ p true 0 5 := fun t => c615 h h4 t _x38 h13 h16 _x41
  have h19 : ¬ p true 4 5 := fun t => c4044 h t h18 h10 h9 h7 h5 _x38 h0 _x41 _x42 h4 _x4 _x3 _x1
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h21 : ¬ p false 2 6 := fun t => c700 h _x4 _x3 h1 t h7 h20
  have h22 : ¬ p false 2 3 := fun t => c632 h _x4 _x2 t h1 h2 h20
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : ¬ p true 1 5 := fun t => c783 h t h6 h23 _x41 h14 _x38
  have h26 : ¬ p true 2 5 := fun t => c3124 h _x38 h11 h23 h1 h20 _x41 t h13 _x5 _x3
  have h27 : ¬ p true 0 4 := fun t => c253 h h4 t h16 h13 h24 h23
  have h28 : ¬ p true 0 1 := fun t => c159 h h4 t h13 h14 h11 h23
  exact c1109 h h28 h17 h15 h27 h25 h26 h19 _x42
theorem c4046 (_x8 : p false 1 3) (_x34 : p true 2 4) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 5 := fun t => c4045 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c4036 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 1 2 := fun t => c312 h _x5 _x2 t _x8 h4 h5
  have h9 : ¬ p false 1 4 := fun t => c588 h _x5 _x4 t _x8 h4 h5
  have h10 : ¬ p false 4 5 := fun t => c512 h _x4 _x1 _x8 h4 h5 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c3623 h _x8 _x42 t h0 h8 _x5 _x4 _x3 _x2 _x1)
  have h12 : ¬ p false 2 6 := fun t => c280 h _x2 _x1 _x8 h2 h5 t
  have h13 : ¬ p false 4 6 := fun t => c508 h _x4 _x1 _x8 h2 h5 t
  have h14 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h16 : ¬ p false 1 6 := fun t => c3303 h h5 h9 _x14 h13 h10 h12 _x8 t h8 _x5 _x4 _x2
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 1 3 := fun t => c795 h h17 t _x33 h0 _x40 _x41
  have h19 : ¬ p true 0 4 := fun t => c485 h h7 t _x40 h0 h14 h17
  have h20 : ¬ p true 0 2 := fun t => c455 h h7 t h0 _x40 h15 h17
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c3069 h h19 h20 h18 t h3 h1 h17 h11 _x40 _x34 _x41 h0 h15)
  have h22 : ¬ p true 1 5 := fun t => c861 h h17 t _x40 h21 _x33 h11
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  have h24 : ¬ p false 3 4 := fun t => c534 h _x4 _x1 h23 h5 h4 t
  have h25 : ¬ p false 2 3 := fun t => c296 h _x2 _x1 h23 h5 h4 t
  exact c3290 h h23 h4 h9 h25 _x14 h24 h10 h5 _x8 h8 _x5 _x4 _x3 _x2
theorem c4047 (_x34 : p true 2 4) (_x33 : p true 2 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 5 := fun t => c4045 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 1 3 := fun t => c4046 h t _x34 _x33 _x40 _x14 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c795 h t h5 _x33 h0 _x40 _x41
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c320 h _x3 _x2 t h7 h3 h2
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c3348 h _x42 h1 h5 h6 _x34 t h0 h8 _x4 _x3 _x2 _x1
  exact c3662 h h6 h5 _x42 h10 h0 h9 _x5 _x4 _x3 _x2 _x1
theorem c4048 (_x8 : p false 1 3) (_x15 : ¬ p false 2 6) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c636 h _x5 _x2 _x13 t _x18 _x21
  have h1 : ¬ p false 2 3 := fun t => c708 h _x5 _x4 _x13 t _x18 _x21
  have h2 : ¬ p false 1 2 := fun t => c312 h _x5 _x2 t _x8 _x18 _x21
  exact c3579 h _x8 _x15 h1 _x20 h0 _x17 _x13 h2 _x5 _x4 _x2 _x1
theorem c4049 (_x33 : p true 2 3) (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 5 := fun t => c4045 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c4036 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p true 2 4 := fun t => c4047 h t _x33 _x40 _x14 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 h7 t h5 h4
  have h9 : ¬ p false 2 3 := fun t => c708 h _x5 _x4 h7 t h4 h5
  have h10 : ¬ p false 3 4 := fun t => c636 h _x5 _x2 h7 t h4 h5
  have h11 : ¬ p false 4 6 := fun t => c644 h _x3 _x2 h7 t h5 h2
  have h12 : ¬ p false 2 6 := fun t => c696 h _x4 _x3 h2 h5 t h7
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h15 : ¬ p false 1 3 := fun t => c4048 h t h12 h11 h7 h2 h4 h5 _x5 _x4 _x2 _x1
  have h16 : p true 1 3 := Classical.byContradiction (fun t => c8 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c795 h t h16 _x33 h0 _x40 _x41
  have h18 : ¬ p true 1 5 := fun t => c809 h t h16 h13 _x41 h14 h0
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : ¬ p false 1 2 := fun t => c320 h _x3 _x2 t h19 h5 h2
  have h22 : ¬ p false 1 4 := fun t => c576 h _x4 _x3 h2 h5 h19 t
  exact c3342 h h20 _x14 h8 h9 h10 h22 h2 h19 h21 _x4 _x3 _x2
theorem c4050 (_x40 : p true 4 5) (_x14 : ¬ p false 2 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 3 5 := fun t => c4045 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c4036 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c4049 h t _x40 _x14 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 1 2 := fun t => c264 h _x5 _x1 t h9 h4 h5
  have h11 : ¬ p false 4 5 := fun t => c632 h _x4 _x2 h9 h4 h5 t
  have h12 : ¬ p false 1 5 := fun t => c296 h _x2 _x1 t h5 h4 h9
  have h13 : ¬ p false 2 4 := fun t => c708 h _x5 _x4 t h9 h4 h5
  have h14 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t h5 h2 h9
  have h15 : ¬ p false 4 6 := fun t => c628 h _x4 _x2 h9 h2 h5 t
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h10 t)
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h20 : ¬ p true 0 1 := fun t => c387 h h7 t h16 h0 _x40 _x41
  have h21 : ¬ p true 0 2 := fun t => c435 h h7 t h16 h17 _x40 _x41
  have h22 : ¬ p true 0 5 := fun t => c491 h h7 t h17 h16 h18 _x41
  have h23 : ¬ p true 0 4 := fun t => c479 h h7 t h18 h0 h17 h19
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c3457 h h22 h21 h20 h17 h8 h3 t h1 h19 h18 h0)
  have h25 : p true 1 3 := Classical.byContradiction (fun t => c1009 h h20 h21 h23 h22 t h8 h1 h3)
  have h26 : ¬ p true 2 6 := fun t => c3381 h _x41 h24 h1 h25 _x42 h19 h18 t h0 h16 _x2 _x1
  have h27 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h26)
  have h28 : ¬ p false 1 3 := fun t => c3623 h t _x42 h26 h0 h10 _x5 _x4 _x3 _x2 _x1
  have h29 : ¬ p false 3 4 := fun t => c666 h _x4 _x2 h27 h5 h2 t
  exact c1262 h h10 h28 h12 h14 h13 h29 h11 h15
theorem c4051 (_x14 : ¬ p false 2 5) (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 5 := fun t => c4045 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c4036 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 4 5 := fun t => c4050 h t _x14 _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c640 h _x3 _x2 t h9 h4 h3
  have h11 : ¬ p false 1 4 := fun t => c520 h _x3 _x1 t h9 h4 h3
  have h12 : ¬ p false 1 3 := fun t => c512 h _x4 _x1 t h3 h4 h9
  have h13 : ¬ p false 2 3 := fun t => c632 h _x4 _x2 t h3 h4 h9
  have h14 : ¬ p false 1 6 := fun t => c540 h _x4 _x1 t h3 h1 h9
  have h15 : ¬ p false 2 6 := fun t => c660 h _x4 _x2 t h3 h1 h9
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h12 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c1162 h h12 h11 t h14 h13 h10 _x14 h15)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h23 : ¬ p true 0 2 := fun t => c203 h h6 t h19 h18 h17 _x41
  have h24 : ¬ p true 0 4 := fun t => c253 h h6 t h17 h18 h19 h22
  have h25 : ¬ p true 0 1 := fun t => c155 h h6 t h18 h19 h16 _x41
  have h26 : ¬ p false 3 4 := fun t => c534 h _x4 _x1 h21 h4 h3 t
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c3358 h h24 h23 h25 h19 h8 t h17 h0 _x42 h20 h16)
  have h28 : p true 3 4 := Classical.byContradiction (fun t => c16 h h26 t)
  exact c851 h h20 h27 h7 h19 h28 _x41
theorem c4052 (_x15 : p false 2 6) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 5 := fun t => c288 h _x3 _x1 t _x14 _x15 _x18
  have h1 : ¬ p false 4 5 := fun t => c700 h _x4 _x3 _x18 _x15 _x14 t
  exact c1262 h _x7 _x8 h0 _x11 _x13 _x16 h1 _x20
theorem c4053 (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x13 : ¬ p false 2 4) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 5 := fun t => c632 h _x4 _x2 _x12 _x18 _x21 t
  have h1 : ¬ p false 1 5 := fun t => c296 h _x2 _x1 t _x21 _x18 _x12
  exact c1262 h _x7 _x8 h1 _x11 _x13 _x16 h0 _x20
theorem c4054 (_x41 : p true 4 6) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 3 6 := fun t => c4036 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 3 5 := fun t => c4045 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c4051 h t _x41 _x42 _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 1 2 := fun t => c268 h _x3 _x1 t h5 h0 h2
  have h7 : ¬ p false 2 4 := fun t => c704 h _x4 _x3 h2 h0 h5 t
  have h8 : ¬ p false 1 3 := fun t => c284 h _x2 _x1 t h2 h0 h5
  have h9 : ¬ p false 3 4 := fun t => c654 h _x4 _x2 h5 h0 h2 t
  have h10 : ¬ p false 4 6 := fun t => c648 h _x4 _x2 h5 h4 h2 t
  have h11 : ¬ p false 1 6 := fun t => c304 h _x2 _x1 t h2 h4 h5
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h6 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h7 t)
  have h14 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h17 : ¬ p false 2 6 := fun t => c4052 h t h11 h10 h9 h8 h7 h6 h5 h2 _x4 _x3 _x1
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p false 2 3 := fun t => c4053 h t h11 h10 h9 h8 h7 h6 h2 h0 _x4 _x2 _x1
  have h20 : ¬ p true 2 5 := fun t => c3381 h _x41 h15 h3 h14 _x42 h16 h13 h18 t h12 _x2 _x1
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  exact c3819 h h18 h3 h12 h20 h15 h21 h13 h14 h16 _x41 _x42
theorem c4055 (_x7 : p false 1 2) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c312 h _x5 _x2 _x7 _x8 t _x21
  have h1 : ¬ p false 2 6 := fun t => c348 h _x5 _x3 _x8 _x7 t _x21
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  exact c833 h _x31 _x30 _x34 h3 h2 _x38
theorem c4056 (_x8 : p false 1 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p false 1 4 := fun t => c552 h _x5 _x3 _x8 t h1 h2
  have h6 : ¬ p false 3 4 := fun t => c504 h _x5 _x1 _x8 t h1 h2
  have h7 : ¬ p false 1 5 := fun t => c556 h _x4 _x3 _x8 t h2 h1
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h11 : ¬ p false 1 2 := fun t => c4055 h t h10 h8 _x8 _x34 _x38 h2 _x5 _x3 _x2
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h h11 t)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c3685 h _x38 h0 _x42 t _x35 h11 _x5 _x4 _x3 _x2 _x1)
  have h14 : ¬ p true 1 6 := fun t => c3468 h h9 t _x8 h2 _x38 h13 _x35 h12 _x5 _x3
  have h15 : ¬ p true 0 3 := fun t => c243 h h4 t h9 h8 h12 h13
  have h16 : ¬ p true 3 6 := fun t => c833 h h10 h8 _x34 h13 t _x38
  have h17 : ¬ p true 0 5 := fun t => c737 h h4 t _x38 h9 _x34 h13
  have h18 : ¬ p true 0 1 := fun t => c171 h h4 t h8 h9 _x33 h13
  have h19 : ¬ p true 0 4 := fun t => c719 h h4 t h9 _x38 _x35 h13
  exact c1143 h h18 h15 h19 h17 h14 h16 h0 _x42
theorem c4057 (_x39 : p true 3 6) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c331 h _x27 t _x35 _x31 _x29 _x39
  have h1 : ¬ p true 1 6 := fun t => c831 h t _x30 _x34 _x35 _x38 _x39
  have h2 : ¬ p true 0 4 := fun t => c711 h _x27 t _x34 _x35 _x38 _x39
  have h3 : ¬ p true 2 6 := fun t => c833 h _x31 _x30 _x34 t _x39 _x38
  have h4 : ¬ p true 0 1 := fun t => c167 h _x27 t _x30 _x34 _x33 _x39
  have h5 : ¬ p true 0 3 := fun t => c3155 h t h4 _x42 _x38 _x30 h1 _x34 _x31 h3 _x41 _x35 _x29
  exact c1159 h h4 h0 h5 h2 h1 h3 _x41 _x42
theorem c4058 (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x7 : p false 1 2) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t h1 h2
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h6 : ¬ p false 4 5 := fun t => c440 h _x4 _x2 _x7 h5 h1 t
  have h7 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 _x7 h5 h0 t
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  exact c3151 h _x32 h9 _x29 _x38 h4 _x42 h8 _x39 _x34 _x30 _x33 _x41 _x35
theorem c4059 (_x7 : p false 1 2) (_x8 : ¬ p false 1 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 2 4 := fun t => c384 h _x5 _x1 _x7 t h2 h3
  have h5 : ¬ p false 1 4 := fun t => c432 h _x5 _x2 _x7 t h2 h3
  have h6 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t h3 h2
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : ¬ p true 3 6 := fun t => c4057 h t h8 h7 h0 _x34 _x38 _x33 h1 _x41 _x42 _x27
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 2 3 := fun t => c264 h _x5 _x1 _x7 t h10 h3
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c4058 h t h9 h7 _x7 h0 _x34 _x38 _x33 h1 _x41 _x42 _x4 _x2)
  have h13 : ¬ p true 0 3 := fun t => c359 h _x27 t _x33 h1 h8 h12
  have h14 : ¬ p true 0 5 := fun t => c497 h _x27 t h1 _x34 h7 h12
  have h15 : ¬ p true 0 4 := fun t => c257 h _x27 t _x34 _x33 h0 h12
  have h16 : ¬ p true 0 2 := fun t => c327 h _x27 t _x33 _x38 h8 h12
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c1137 h h16 h13 h15 h14 t h9 _x41 _x42)
  have h18 : ¬ p true 4 5 := fun t => c845 h h12 h7 t _x38 _x33 h17
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c438 h _x5 _x2 _x7 t h2 h19
  have h21 : ¬ p false 2 6 := fun t => c390 h _x5 _x1 _x7 t h2 h19
  exact c1162 h _x8 h5 h6 h20 h11 h4 _x14 h21
theorem c4060 (_x40 : p true 4 5) (_x13 : ¬ p false 2 4) (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x34 : p true 2 4) (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p true 1 4 := fun t => c821 h t h1 _x39 _x36 h2 _x40
  have h5 : ¬ p true 1 5 := fun t => c819 h t h1 _x39 _x36 _x34 _x40
  have h6 : ¬ p false 3 5 := fun t => c3343 h _x40 _x42 t h1 _x32 _x34 _x36 h2 _x7 _x4 _x3 _x2 _x1
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h5)
  have h9 : ¬ p false 3 4 := fun t => c564 h _x5 _x3 t h7 h0 h3
  exact c3319 h h8 _x8 h9 h6 _x14 _x13 h7 h3 _x7 _x4 _x3 _x2
theorem c4061 (_x32 : ¬ p true 1 6) (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c3685 h _x38 h1 _x42 t h0 _x7 _x5 _x4 _x3 _x2 _x1)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h8 : ¬ p false 2 4 := fun t => c3473 h _x32 h4 _x42 _x38 t h2 h0 h3 _x5 _x3 _x2 _x1
  have h9 : ¬ p true 4 5 := fun t => c4060 h t h8 _x32 _x39 h2 _x7 _x8 _x34 _x14 _x42 _x5 _x4 _x3 _x2 _x1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c544 h _x3 _x1 h7 h5 h10 t
  have h12 : ¬ p false 3 4 := fun t => c548 h _x3 _x1 h7 h6 h10 t
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c3333 h h13 t _x42 _x38 h4 _x32 _x34 h2 h0 _x7 _x5 _x4 _x3 _x2 _x1
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 3 6 := fun t => c578 h _x5 _x3 t h7 h15 h10
  have h17 : ¬ p false 2 6 := fun t => c400 h _x2 _x1 h15 h10 h6 t
  exact c1412 h _x7 h8 _x14 h17 _x8 h12 h11 h16
theorem c4062 (_x39 : p true 3 6) (_x7 : ¬ p false 1 2) (_x8 : ¬ p false 1 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c3685 h _x38 h4 _x42 t h2 _x7 _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p true 0 1 := fun t => c279 h h1 t h3 _x38 h2 h5
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 0 5 := fun t => c379 h h1 t _x38 h3 h7 h5
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c4061 h t _x39 _x7 _x8 _x34 _x38 _x14 _x42 _x5 _x4 _x3 _x2 _x1)
  have h12 : ¬ p true 0 3 := fun t => c365 h h1 t _x38 h2 h7 h11
  have h13 : ¬ p true 1 4 := fun t => c831 h h11 t _x34 h2 _x38 _x39
  have h14 : ¬ p true 0 2 := fun t => c335 h h1 t h2 _x38 h3 h11
  have h15 : ¬ p true 4 5 := fun t => c815 h h11 h3 _x38 t _x34 h5
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c1058 h h6 h14 h12 h8 h13 t h15 h4)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h19 : ¬ p false 3 5 := fun t => c524 h _x3 _x1 h16 h9 h10 t
  have h20 : ¬ p true 1 5 := fun t => c857 h h11 t _x38 h17 _x34 h5
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c416 h _x2 _x1 h21 h10 h9 t
  have h23 : ¬ p false 3 4 := fun t => c536 h _x3 _x1 h21 h10 h9 t
  exact c3332 h h21 h19 h23 _x8 h22 _x14 h18 h9 _x7 _x3 _x2 _x1
theorem c4063 (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c725 h _x27 t _x40 _x38 _x33 _x36
  have h1 : ¬ p true 0 3 := fun t => c695 h _x27 t _x38 _x40 _x34 _x36
  exact c1143 h _x22 h1 h0 _x26 _x32 _x39 _x41 _x42
theorem c4064 (_x32 : ¬ p true 1 6) (_x39 : ¬ p true 3 6) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x27 : p true 0 6) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 0 1 := fun t => c279 h _x27 t _x29 _x38 _x35 _x36
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p true 4 5 := fun t => c4063 h t _x32 _x39 h1 _x26 _x36 _x34 _x38 _x33 _x41 _x42 _x27
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h5 h2 h0
  have h7 : ¬ p false 1 4 := fun t => c520 h _x3 _x1 t h5 h3 h0
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : ¬ p true 0 3 := fun t => c351 h _x27 t _x29 h8 _x35 _x36
  exact c3292 h _x26 h10 h1 _x41 h8 _x39 _x33 _x42 h9 _x38 _x32
theorem c4065 (_x34 : p true 2 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p false 1 3 := fun t => c4056 h t _x34 _x38 _x33 h0 _x42 _x5 _x4 _x3 _x2 _x1
  have h7 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h8 : ¬ p false 1 2 := fun t => c4059 h t h6 _x34 _x38 _x33 _x14 h1 _x42 h5 _x5 _x4 _x2 _x1
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c3685 h _x38 h1 _x42 t h0 h8 _x5 _x4 _x3 _x2 _x1)
  have h11 : ¬ p true 0 5 := fun t => c379 h h5 t _x38 h7 h9 h10
  have h12 : ¬ p true 3 6 := fun t => c4062 h t h8 h6 _x34 _x38 _x14 _x42 _x5 _x4 _x3 _x2 _x1
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c4064 h t h12 h11 h10 h7 _x34 _x38 _x33 h0 h1 _x42 h5 _x3 _x1)
  have h15 : ¬ p true 4 5 := fun t => c815 h h14 h7 _x38 t _x34 h10
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c640 h _x3 _x2 t h16 h3 h13
  have h18 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h16 h2 h13
  have h19 : ¬ p false 1 4 := fun t => c520 h _x3 _x1 t h16 h3 h13
  have h20 : ¬ p false 2 3 := fun t => c632 h _x4 _x2 t h13 h3 h16
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h22 : ¬ p true 3 4 := fun t => c857 h h14 h21 _x38 t _x34 h10
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h22)
  have h24 : ¬ p false 2 6 := fun t => c668 h _x3 _x2 t h3 h16 h23
  have h25 : ¬ p false 1 6 := fun t => c548 h _x3 _x1 t h3 h16 h23
  exact c1162 h h6 h19 h18 h25 h20 h17 _x14 h24
theorem c4066 (_x8 : p false 1 3) (_x13 : p false 2 4) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t h0 h2 _x13
  have h4 : ¬ p false 2 3 := fun t => c672 h _x5 _x3 t _x13 h2 h0
  have h5 : ¬ p false 1 2 := fun t => c384 h _x5 _x1 t _x13 h2 h0
  have h6 : ¬ p false 3 5 := fun t => c644 h _x3 _x2 _x13 h2 h0 t
  have h7 : ¬ p false 1 4 := fun t => c552 h _x5 _x3 _x8 t h2 h0
  have h8 : ¬ p false 3 4 := fun t => c504 h _x5 _x1 _x8 t h2 h0
  have h9 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t h2 _x13
  have h10 : ¬ p false 1 6 := fun t => c3467 h t _x8 h0 _x13 h5 _x5 _x4 _x3 _x2
  exact c1212 h h5 h7 h3 h10 h4 h8 h6 h9
theorem c4068 (_x40 : ¬ p true 4 5) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c3551 h _x26 _x23 _x22 _x40 _x41 t _x32 _x38 _x34 _x35 _x28)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c3474 h _x26 _x23 _x22 _x31 _x33 t _x41 _x40 _x32 _x34 _x35)
  exact c839 h _x32 h1 h0 _x38 _x35 _x36
theorem c4069 (_x38 : p true 3 5) (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c4065 h t _x38 _x33 _x14 _x42 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p false 1 2 := fun t => c384 h _x5 _x1 t h7 h2 h3
  have h9 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t h3 h2 h7
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c3685 h _x38 h1 _x42 t h0 h8 _x5 _x4 _x3 _x2 _x1)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h13 : ¬ p true 0 1 := fun t => c291 h h5 t h12 _x38 _x33 h11
  have h14 : ¬ p false 1 3 := fun t => c4066 h t h7 _x42 _x5 _x4 _x3 _x2 _x1
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h14 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c3473 h t h15 _x42 _x38 h7 h11 h0 h10 _x5 _x3 _x2 _x1)
  have h17 : ¬ p true 0 5 := fun t => c379 h h5 t _x38 h15 h10 h11
  have h18 : ¬ p true 0 2 := fun t => c335 h h5 t h0 _x38 h15 h16
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c4068 h t h18 h17 h16 h13 h12 h11 h10 h6 _x38 _x33 h0 h1)
  have h20 : ¬ p true 3 4 := fun t => c807 h h16 h15 t h19 h0 h11
  have h21 : ¬ p true 1 4 := fun t => c845 h h16 t h19 _x38 _x33 h11
  exact c3524 h h17 h18 h13 h1 h21 h12 h20 _x38 h6 h11 h10
theorem c4070 (_x7 : p false 1 2) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 4 := fun t => c644 h _x3 _x2 t _x20 _x21 _x17
  have h1 : ¬ p false 2 3 := fun t => c628 h _x4 _x2 t _x17 _x21 _x20
  have h2 : ¬ p false 1 3 := fun t => c508 h _x4 _x1 t _x17 _x21 _x20
  have h3 : ¬ p false 1 4 := fun t => c524 h _x3 _x1 t _x20 _x21 _x17
  have h4 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t _x21 _x20
  have h5 : ¬ p false 1 6 := fun t => c320 h _x3 _x2 _x7 t _x21 _x17
  have h6 : ¬ p false 2 6 := fun t => c272 h _x3 _x1 _x7 t _x21 _x17
  exact c1162 h h2 h3 h4 h5 h1 h0 _x14 h6
theorem c4071 (_x32 : ¬ p true 1 6) (_x7 : ¬ p false 1 2) (_x38 : ¬ p true 3 5) (_x35 : p true 2 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h5 : ¬ p false 2 4 := fun t => c644 h _x3 _x2 t h3 h1 h4
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h7 : ¬ p false 1 3 := fun t => c508 h _x4 _x1 t h4 h1 h3
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c3348 h _x42 _x38 h8 _x32 h6 t _x35 _x7 _x4 _x3 _x2 _x1
  exact c3662 h _x32 h8 _x42 h9 _x35 h0 _x5 _x4 _x3 _x2 _x1
theorem c4072 (_x16 : p false 3 4) (_x17 : p false 3 5) (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c644 h _x3 _x2 t h2 h0 _x17
  have h4 : ¬ p false 2 3 := fun t => c628 h _x4 _x2 t _x17 h0 h2
  have h5 : ¬ p false 1 3 := fun t => c508 h _x4 _x1 t _x17 h0 h2
  have h6 : ¬ p false 1 4 := fun t => c524 h _x3 _x1 t h2 h0 _x17
  have h7 : ¬ p false 1 6 := fun t => c542 h _x5 _x1 t h2 _x16 _x17
  have h8 : ¬ p false 2 6 := fun t => c666 h _x4 _x2 t h0 _x17 _x16
  have h9 : ¬ p false 1 5 := fun t => c536 h _x3 _x1 t h0 h2 _x16
  exact c1162 h h5 h6 h9 h7 h4 h3 _x14 h8
theorem c4073 (_x33 : p true 2 3) (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c4069 h t _x33 _x14 _x42 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c524 h _x3 _x1 t h2 h3 h7
  have h9 : ¬ p false 1 3 := fun t => c508 h _x4 _x1 t h7 h3 h2
  have h10 : ¬ p false 2 4 := fun t => c644 h _x3 _x2 t h2 h3 h7
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h12 : p true 1 3 := Classical.byContradiction (fun t => c8 h h9 t)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  have h14 : ¬ p false 1 2 := fun t => c4070 h t h7 _x14 h2 h3 _x4 _x3 _x2 _x1
  have h15 : p true 1 2 := Classical.byContradiction (fun t => c7 h h14 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c4071 h t h14 h6 h0 _x42 _x5 _x4 _x3 _x2 _x1)
  have h17 : ¬ p true 0 5 := fun t => c497 h h5 t h0 h13 h11 h16
  have h18 : ¬ p true 0 4 := fun t => c257 h h5 t h13 _x33 h12 h16
  have h19 : ¬ p true 0 3 := fun t => c239 h h5 t _x33 h13 h11 h16
  have h20 : ¬ p false 3 4 := fun t => c4072 h t h7 _x14 _x42 _x5 _x4 _x3 _x2 _x1
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : ¬ p true 2 6 := fun t => c3383 h h21 h8 h6 h12 _x42 h16 h13 t h0 h15 _x4 _x3 _x2 _x1
  have h23 : ¬ p true 0 2 := fun t => c215 h h5 t h13 h21 h12 h16
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h25 : p true 3 6 := Classical.byContradiction (fun t => c1137 h h23 h19 h18 h17 h22 t h1 _x42)
  have h26 : ¬ p false 4 5 := fun t => c664 h _x3 _x2 h24 h2 t h7
  have h27 : ¬ p true 4 5 := fun t => c843 h h16 h11 t h0 _x33 h25
  exact c19 h h26 h27
theorem c4074 (_x8 : p false 1 3) (_x38 : p true 3 5) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x20 : p false 4 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 4 := fun t => c624 h _x5 _x2 _x12 t _x20 _x21
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h2 : ¬ p false 1 4 := fun t => c552 h _x5 _x3 _x8 t _x20 _x21
  have h3 : ¬ p false 1 6 := fun t => c324 h _x5 _x2 _x12 _x8 t _x21
  have h4 : ¬ p false 2 6 := fun t => c276 h _x5 _x1 _x8 _x12 t _x21
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h4 t)
  exact c839 h h6 h5 h1 _x38 _x35 h7
theorem c4075 (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 2 3 := fun t => c4073 h t _x14 _x42 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p false 3 5 := fun t => c628 h _x4 _x2 h5 t h0 h2
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p false 1 3 := fun t => c4074 h t h7 h5 h3 h2 h0 _x5 _x3 _x2 _x1
  have h9 : ¬ p false 2 4 := fun t => c672 h _x5 _x3 h5 t h2 h0
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p false 1 4 := fun t => c432 h _x5 _x2 _x7 t h2 h0
  have h12 : ¬ p false 1 5 := fun t => c436 h _x4 _x2 _x7 t h0 h2
  have h13 : ¬ p false 3 6 := fun t => c264 h _x5 _x1 _x7 h5 t h0
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h17 : p true 2 6 := Classical.byContradiction (fun t => c3158 h h10 h13 t h1 h3 h8 _x7 _x5 _x4 _x3 _x2 _x1)
  exact c833 h h15 h14 h10 h17 h16 h7
theorem c4076 (_x14 : ¬ p false 2 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 2 3 := fun t => c4073 h t _x14 _x42 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h6)
  have h8 : ¬ p false 2 4 := fun t => c672 h _x5 _x3 h7 t h1 h2
  have h9 : ¬ p false 3 5 := fun t => c628 h _x4 _x2 h7 t h2 h1
  have h10 : ¬ p false 3 4 := fun t => c624 h _x5 _x2 h7 t h1 h2
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h14 : ¬ p false 1 3 := fun t => c4074 h t h12 h7 h5 h1 h2 _x5 _x3 _x2 _x1
  have h15 : p true 1 3 := Classical.byContradiction (fun t => c8 h h14 t)
  have h16 : ¬ p false 1 2 := fun t => c4075 h t _x14 _x42 _x5 _x4 _x3 _x2 _x1
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c7 h h16 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c3685 h h12 h0 _x42 t h5 h16 _x5 _x4 _x3 _x2 _x1)
  have h19 : ¬ p true 3 6 := fun t => c4062 h t h16 h14 h11 h12 _x14 _x42 _x5 _x4 _x3 _x2 _x1
  have h20 : ¬ p true 0 5 := fun t => c379 h h4 t h12 h15 h17 h18
  have h21 : ¬ p true 0 1 := fun t => c279 h h4 t h15 h12 h5 h18
  have h22 : ¬ p true 0 4 := fun t => c259 h h4 t h13 h15 h17 h18
  have h23 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h24 : ¬ p false 4 5 := fun t => c632 h _x4 _x2 h7 h23 h2 t
  have h25 : ¬ p false 1 4 := fun t => c176 h _x2 _x1 t h1 h23 h7
  have h26 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c9 h h25 t)
  have h28 : ¬ p true 1 6 := fun t => c807 h t h15 h13 h26 h5 h18
  exact c3325 h h20 h22 h21 h19 h26 h0 h27 _x42 h12 h28 h17
theorem c4077 (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c4076 h t _x42 _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h4 : ¬ p false 1 2 := fun t => c388 h _x4 _x1 t h0 h2 h3
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c3852 h t h1 _x42 h0 h5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 h0 h2 h3 t
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t h3 h2 h0
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c3685 h _x38 h1 _x42 t _x35 h4 _x5 _x4 _x3 _x2 _x1)
  exact c839 h h6 h10 h8 _x38 _x35 h11
theorem c4078 (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4076 h t _x42 _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 2 3 := fun t => c676 h _x4 _x3 t h3 h0 h2
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p false 1 2 := fun t => c388 h _x4 _x1 t h3 h0 h2
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h h8 t)
  have h10 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 h3 h0 h2 t
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c3852 h t h1 _x42 h3 h9 _x4 _x3 _x2 _x1)
  have h13 : ¬ p true 0 4 := fun t => c261 h h7 t h11 h5 h9 h12
  have h14 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t h2 h0 h3
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 0 2 := fun t => c207 h h7 t h5 h11 h15 h12
  have h17 : ¬ p false 1 3 := fun t => c3853 h t h2 h0 h3 h8 _x4 _x3 _x2 _x1
  have h18 : p true 1 3 := Classical.byContradiction (fun t => c8 h h17 t)
  have h19 : ¬ p true 0 5 := fun t => c381 h h7 t _x38 h5 h9 h12
  have h20 : ¬ p true 2 5 := fun t => c4077 h t _x38 _x42 _x5 _x4 _x3 _x2 _x1
  have h21 : ¬ p true 3 6 := fun t => c3858 h t h12 h2 _x42 h20 h8 _x4 _x3 _x2 _x1
  have h22 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h21)
  have h23 : ¬ p false 2 4 := fun t => c704 h _x4 _x3 h22 h0 h3 t
  have h24 : ¬ p false 4 5 := fun t => c652 h _x3 _x2 h3 t h2 h22
  have h25 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h27 : ¬ p true 0 3 := fun t => c575 h h7 t _x38 h25 h15 h12
  have h28 : ¬ p true 2 6 := fun t => c815 h h12 h18 _x38 h25 h26 t
  exact c1137 h h16 h27 h13 h19 h28 h21 h1 _x42
theorem c4079 (_x42 : ¬ p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 4 6 := fun t => c4054 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c4076 h t _x42 _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 1 2 := fun t => c388 h _x4 _x1 t h3 h0 h2
  have h5 : ¬ p false 1 4 := fun t => c404 h _x2 _x1 t h2 h0 h3
  have h6 : ¬ p false 1 3 := fun t => c3853 h t h2 h0 h3 h4 _x4 _x3 _x2 _x1
  have h7 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 h3 h0 h2 t
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h6 t)
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c3852 h t h1 _x42 h3 h8 _x4 _x3 _x2 _x1)
  have h12 : ¬ p true 3 5 := fun t => c4078 h t _x42 _x5 _x4 _x3 _x2 _x1
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c648 h _x4 _x2 h3 h13 t h2
  have h15 : ¬ p false 2 6 := fun t => c692 h _x4 _x3 h13 h3 t h2
  have h16 : ¬ p false 2 4 := fun t => c644 h _x3 _x2 t h2 h0 h13
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c3858 h h17 h11 h2 _x42 t h4 _x4 _x3 _x2 _x1)
  exact c3383 h h10 h5 h12 h9 _x42 h11 h19 h18 h20 h8 _x4 _x3 _x2 _x1
theorem c4080 (_x8 : p false 1 3) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : ¬ p true 0 3 := fun t => c691 h h1 t _x38 _x35 _x34 _x41
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 3 6 := fun t => c312 h _x5 _x2 _x7 _x8 t _x21
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c3966 h _x38 t _x7 _x34 h5 _x41 _x21 _x5 _x4 _x3 _x2 _x1
  have h7 : ¬ p true 0 4 := fun t => c711 h h1 t _x34 _x35 _x38 h5
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : ¬ p false 3 4 := fun t => c70 h _x5 _x2 _x7 _x8 t h8
  have h10 : ¬ p false 1 6 := fun t => c560 h _x4 _x3 _x8 t _x21 h8
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : ¬ p true 1 3 := fun t => c803 h h12 t h11 _x34 _x35 h3
  have h14 : ¬ p true 0 2 := fun t => c635 h h1 t _x34 h11 _x38 h3
  have h15 : ¬ p true 1 4 := fun t => c839 h h12 t h11 _x38 _x35 _x36
  have h16 : ¬ p true 0 5 := fun t => c737 h h1 t _x38 h11 _x34 _x36
  have h17 : ¬ p true 1 5 := fun t => c853 h h12 t _x35 _x34 h11 h5
  have h18 : ¬ p true 1 2 := fun t => c755 h h12 t _x34 h11 _x38 h3
  exact c911 h h14 h2 h7 h16 h18 h13 h15 h17
theorem c4081 (_x36 : p true 2 6) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 3 := fun t => c4080 h t _x36 _x34 _x7 _x21 _x41 _x35 _x38 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 1 4 := fun t => c817 h t h2 _x38 h0 _x36 _x34
  have h4 : ¬ p true 1 6 := fun t => c811 h t h2 _x38 _x35 _x34 _x41
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h7 : ¬ p false 3 4 := fun t => c564 h _x5 _x3 t h5 h6 _x21
  have h8 : ¬ p false 4 5 := fun t => c440 h _x4 _x2 _x7 h6 _x21 t
  have h9 : ¬ p false 2 3 := fun t => c356 h _x5 _x3 t _x7 h6 _x21
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  exact c3002 h h0 _x41 h12 _x36 h11 _x34 _x38 h10 _x35
theorem c4082 (_x34 : p true 2 4) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 2 6 := fun t => c4081 h t _x34 _x7 _x21 _x41 _x35 _x38 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p false 1 3 := fun t => c348 h _x5 _x3 t _x7 h2 _x21
  have h4 : ¬ p false 1 4 := fun t => c468 h _x5 _x4 t _x7 h2 _x21
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h7 : ¬ p true 1 6 := fun t => c811 h t h5 _x38 _x35 _x34 _x41
  have h8 : ¬ p true 2 3 := fun t => c797 h h6 h5 t _x35 h0 _x41
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  exact c356 h _x5 _x3 h10 _x7 h9 _x21
theorem c4083 (_x7 : p false 1 2) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 2 4 := fun t => c4082 h t _x7 _x21 _x41 h0 _x38 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p true 3 6 := fun t => c4022 h _x38 _x14 h1 t _x41 _x21 _x5 _x4 _x3 _x2 _x1
  have h4 : ¬ p false 1 6 := fun t => c476 h _x5 _x4 h2 _x7 t _x21
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : ¬ p false 1 3 := fun t => c312 h _x5 _x2 _x7 t h5 _x21
  have h8 : ¬ p false 2 3 := fun t => c264 h _x5 _x1 _x7 t h5 _x21
  have h9 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 h2 t _x21 h5
  have h10 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  exact c795 h h6 h10 h11 h0 h12 _x41
theorem c4084 (_x11 : p false 1 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 3 := fun t => c765 h t _x28 _x34 _x41 _x42 _x38
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t h1 _x11 _x21
  have h3 : ¬ p false 4 5 := fun t => c560 h _x4 _x3 h1 _x11 _x21 t
  have h4 : ¬ p false 3 4 := fun t => c596 h _x5 _x4 t h1 _x11 _x21
  have h5 : ¬ p false 2 6 := fun t => c3688 h _x11 h1 _x41 _x42 t _x28 _x5 _x4 _x3 _x2
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  exact c3002 h _x42 _x41 h6 h9 h7 _x34 _x38 h8 _x35
theorem c4085 (_x33 : p true 2 3) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 1 5 := fun t => c855 h _x32 t _x38 _x33 _x34 _x41
  have h2 : ¬ p true 4 5 := fun t => c747 h _x32 h0 _x33 _x38 t _x41
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  exact c3990 h _x8 h3 _x14 h4 _x7 _x21 _x6 _x4 _x3 _x2 _x1
theorem c4086 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x28 : p true 1 2) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c765 h t _x28 _x34 _x41 _x42 _x38
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c759 h _x32 _x28 _x34 _x40 _x38 t
  have h3 : ¬ p true 1 4 := fun t => c3393 h t _x40 _x28 _x41 h0 _x38 _x42 _x32 _x34 _x36 _x35
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  exact c588 h _x5 _x4 h5 h1 h4 _x21
theorem c4087 (_x19 : p false 4 5) (_x34 : p true 2 4) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 2 := fun t => c4083 h t _x21 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : ¬ p true 1 3 := fun t => c765 h t h2 _x34 _x41 h0 _x38
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 3 6 := fun t => c3988 h _x38 _x14 _x19 h1 _x34 t _x41 _x21 _x5 _x4 _x3 _x2 _x1
  have h6 : ¬ p false 3 6 := fun t => c512 h _x4 _x1 h4 t _x21 _x19
  exact c18 h h6 h5
theorem c4088 (_x34 : p true 2 4) (_x21 : p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c4083 h t _x21 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : ¬ p true 1 3 := fun t => c765 h t h1 _x34 _x41 h3 _x38
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c4084 h t _x34 h1 _x21 _x41 h2 _x38 h3 _x5 _x4 _x3 _x2
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c4085 h t h8 h6 _x34 h0 _x21 _x41 _x14 _x38 h4 _x4 _x3 _x2 _x1
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c276 h _x5 _x1 h6 h10 t _x21
  have h12 : ¬ p false 4 5 := fun t => c4087 h t _x34 _x21 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  exact c4086 h h14 h13 h8 _x34 h1 _x21 _x41 h2 _x38 h3 _x5 _x4
theorem c4089 (_x21 : p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p false 1 2 := fun t => c4083 h t _x21 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h h4 t)
  have h6 : ¬ p true 2 4 := fun t => c4088 h t _x21 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : ¬ p true 3 6 := fun t => c4022 h _x38 _x14 h6 t _x41 _x21 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c708 h _x5 _x4 h7 t h9 _x21
  have h11 : ¬ p false 3 4 := fun t => c636 h _x5 _x2 h7 t h9 _x21
  have h12 : ¬ p false 4 5 := fun t => c640 h _x3 _x2 h7 t _x21 h9
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h16 : ¬ p true 0 2 := fun t => c623 h h3 t h13 h14 h15 h1
  have h17 : ¬ p true 1 4 := fun t => c749 h t h5 h13 _x38 h1 _x41
  have h18 : ¬ p true 1 3 := fun t => c777 h t h5 h0 h1 _x41 h14
  have h19 : ¬ p true 0 4 := fun t => c715 h h3 t h14 h13 h0 h1
  have h20 : ¬ p true 0 3 := fun t => c675 h h3 t h13 h0 h15 _x41
  exact c2993 h h5 h17 h18 h16 h19 h20 h1 _x41 _x38 h14 h0 h13
theorem c4090 (_x40 : p true 4 5) (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x11 : p false 1 6) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 3 4 := fun t => c3002 h _x42 _x41 _x33 _x36 _x40 _x34 _x38 t _x35
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p false 3 6 := fun t => c198 h _x4 _x2 _x7 _x11 t h1
  have h3 : ¬ p true 3 6 := fun t => c3025 h _x29 _x24 _x4 _x38 _x42 _x34 t _x41 _x40 h1 _x35 _x33
  exact c18 h h2 h3
theorem c4091 (_x33 : p true 2 3) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c691 h _x27 t _x38 _x35 _x34 _x41
  have h1 : ¬ p true 0 4 := fun t => c707 h _x27 t _x34 _x33 _x38 _x42
  have h2 : ¬ p true 4 5 := fun t => c4090 h t _x33 _x29 _x36 _x11 h0 _x34 _x7 _x41 _x35 _x38 _x42 _x4 _x2
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 3 4 := fun t => c70 h _x5 _x2 _x7 _x8 t h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c635 h _x27 t _x34 h5 _x38 _x42
  exact c2995 h _x29 h6 h1 h0 _x42 _x41 _x36 _x34 _x38 h5 _x35 _x33
theorem c4092 (_x39 : p true 3 6) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x12 : p false 2 3) (_x36 : p true 2 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 4 := fun t => c781 h t _x28 _x36 _x39 _x38 _x40
  have h1 : ¬ p true 3 4 := fun t => c3184 h _x38 _x42 _x41 _x39 _x36 _x40 t
  have h2 : ¬ p true 1 5 := fun t => c763 h t _x28 _x34 _x41 _x39 _x38
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  exact c86 h _x5 _x2 _x12 h4 h3 h5
theorem c4093 (_x18 : p false 3 6) (_x12 : p false 2 3) (_x11 : p false 1 6) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c236 h _x4 _x3 _x12 _x7 _x11 t
  have h1 : ¬ p false 1 4 := fun t => c208 h _x4 _x2 _x12 _x18 _x11 t
  have h2 : ¬ p false 3 5 := fun t => c318 h _x5 _x2 _x7 _x11 _x18 t
  have h3 : ¬ p false 2 4 := fun t => c246 h _x4 _x3 _x18 _x11 _x7 t
  have h4 : ¬ p false 3 4 := fun t => c198 h _x4 _x2 _x7 _x11 _x18 t
  have h5 : ¬ p false 1 5 := fun t => c328 h _x5 _x2 _x12 _x18 _x11 t
  exact c1762 h h1 h3 h4 h0 h5 _x14 h2 _x21
theorem c4094 (_x40 : p true 4 5) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x12 : p false 2 3) (_x36 : p true 2 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : ¬ p true 1 4 := fun t => c2371 h t h1 _x38 h0 _x40 _x41 _x42
  have h3 : ¬ p true 3 4 := fun t => c3184 h _x38 _x42 _x41 h0 _x36 _x40 t
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h6 : ¬ p false 4 5 := fun t => c82 h _x5 _x2 _x12 _x8 h4 t
  have h7 : ¬ p false 2 6 := fun t => c220 h _x3 _x2 t _x11 h4 h5
  have h8 : ¬ p false 3 5 := fun t => c74 h _x5 _x2 _x7 h4 h5 t
  have h9 : ¬ p false 1 5 := fun t => c86 h _x5 _x2 _x12 h5 h4 t
  exact c1863 h h9 _x14 h8 h6 _x6 h7 _x18 _x20
theorem c4095 (_x12 : p false 2 3) (_x36 : p true 2 6) (_x11 : p false 1 6) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c236 h _x4 _x3 _x12 _x7 _x11 t
  have h1 : ¬ p false 3 6 := fun t => c4093 h t _x12 _x11 _x7 _x21 _x14 _x5 _x4 _x3 _x2
  have h2 : ¬ p true 4 5 := fun t => c4094 h t h1 h0 _x12 _x36 _x11 _x8 _x7 _x41 _x14 _x38 _x42 _x6 _x5 _x3 _x2
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 _x7 _x8 t h3
  have h5 : ¬ p false 2 4 := fun t => c106 h _x5 _x3 _x8 _x7 t h3
  have h6 : ¬ p false 3 4 := fun t => c70 h _x5 _x2 _x7 _x8 t h3
  have h7 : ¬ p false 1 5 := fun t => c116 h _x4 _x3 _x12 _x7 t h3
  have h8 : ¬ p false 1 4 := fun t => c114 h _x5 _x3 _x12 _x7 t h3
  exact c1762 h h8 h5 h6 h0 h7 _x14 h4 _x21
theorem c4096 (_x36 : p true 2 6) (_x32 : ¬ p true 1 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 3 := fun t => c691 h h1 t _x38 h2 _x34 _x41
  have h4 : ¬ p false 2 3 := fun t => c4095 h t _x36 h0 _x8 _x7 _x21 _x41 _x14 _x38 _x42 _x6 _x5 _x4 _x3 _x2
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c735 h h1 t _x38 h5 _x34 _x41
  have h7 : ¬ p true 0 4 := fun t => c707 h h1 t _x34 h5 _x38 _x42
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c4091 h h5 t _x36 h0 _x8 _x34 _x7 _x41 h2 _x38 _x42 h1 _x5 _x4 _x2)
  have h9 : ¬ p true 1 2 := fun t => c765 h h8 t _x34 _x41 _x42 _x38
  have h10 : ¬ p true 1 4 := fun t => c813 h t h8 _x38 h2 _x36 _x41
  have h11 : ¬ p true 1 5 := fun t => c793 h t h8 h5 _x34 _x41 _x42
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c908 h t h3 h7 h6 h9 h10 h11 _x32)
  have h13 : ¬ p true 3 4 := fun t => c647 h h1 h12 h2 _x38 t _x41
  have h14 : ¬ p true 4 5 := fun t => c627 h h1 h12 h5 _x38 t _x41
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  exact c70 h _x5 _x2 _x7 _x8 h15 h16
theorem c4097 (_x32 : ¬ p true 1 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : ¬ p true 2 6 := fun t => c4096 h t _x32 _x8 _x34 _x7 _x21 _x41 _x14 _x38 _x42 _x6 _x5 _x4 _x3 _x2
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c338 h _x5 _x2 h2 h0 _x8 t
  have h4 : ¬ p false 1 5 := fun t => c3687 h t _x34 h0 _x8 _x41 _x42 h2 _x5 _x4 _x2
  have h5 : ¬ p false 3 4 := fun t => c218 h _x4 _x2 h2 h0 _x8 t
  have h6 : ¬ p false 2 4 := fun t => c232 h _x4 _x3 _x8 h0 h2 t
  have h7 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 _x7 h2 t
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c1762 h t h6 h5 h7 h4 _x14 h3 _x21)
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h10 : ¬ p false 4 5 := fun t => c458 h _x5 _x2 h2 h0 h8 t
  have h11 : ¬ p false 3 6 := fun t => c222 h _x4 _x2 h2 t _x8 h8
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  exact c2332 h h9 _x38 _x42 _x41 h12 h13
theorem c4098 (_x33 : p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c735 h _x27 t _x38 _x33 _x34 _x41
  have h1 : ¬ p true 0 4 := fun t => c707 h _x27 t _x34 _x33 _x38 _x42
  have h2 : ¬ p true 1 4 := fun t => c827 h _x32 t _x34 _x33 _x38 _x42
  have h3 : ¬ p true 1 5 := fun t => c855 h _x32 t _x38 _x33 _x34 _x41
  have h4 : ¬ p true 1 2 := fun t => c747 h _x32 t _x33 _x38 _x40 _x41
  have h5 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  exact c911 h h5 _x24 h1 h0 h4 _x29 h2 h3
theorem c4099 (_x28 : p true 1 2) (_x40 : p true 4 5) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 0 3 := fun t => c691 h _x27 t _x38 _x35 _x34 _x41
  have h1 : ¬ p true 1 3 := fun t => c811 h _x32 t _x38 _x35 _x34 _x41
  have h2 : ¬ p true 2 3 := fun t => c4098 h t _x40 h1 _x32 h0 _x34 _x41 _x38 _x42 _x27
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 _x40 _x42
  have h5 : ¬ p true 3 6 := fun t => c759 h _x32 _x28 _x34 _x40 _x38 t
  have h6 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 _x34 t _x38 _x42
  have h7 : ¬ p true 1 5 := fun t => c3396 h h4 t h2 h5 _x40 _x41 h1 h6 _x32 _x34 _x36 _x35 _x28
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  exact c140 h _x5 _x4 h8 h3 _x7 h9
theorem c4100 (_x37 : p true 3 4) (_x28 : ¬ p true 1 2) (_x36 : p true 2 6) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c635 h _x27 t _x34 _x37 _x38 _x42
  have h1 : ¬ p true 1 4 := fun t => c839 h _x32 t _x37 _x38 _x35 _x36
  have h2 : ¬ p true 0 4 := fun t => c719 h _x27 t _x37 _x38 _x35 _x36
  have h3 : ¬ p true 0 5 := fun t => c737 h _x27 t _x38 _x37 _x34 _x36
  have h4 : ¬ p true 1 5 := fun t => c857 h _x32 t _x38 _x37 _x34 _x36
  exact c911 h h0 _x24 h2 h3 _x28 _x29 h1 h4
theorem c4101 (_x18 : ¬ p false 3 6) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x19 : ¬ p false 4 5) (_x11 : ¬ p false 1 6) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c1866 h _x10 _x14 _x17 _x19 _x6 _x11 t _x18)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c1864 h _x10 _x14 _x17 _x19 _x6 _x11 _x18 t)
  exact c228 h _x4 _x3 _x8 _x7 h0 h1
theorem c4102 (_x40 : p true 4 5) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c4097 h t _x8 _x34 _x7 h3 _x41 _x14 _x38 h2 h1 _x5 _x4 _x3 _x2)
  have h5 : ¬ p true 1 3 := fun t => c811 h h4 t _x38 h0 _x34 _x41
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h7 : ¬ p true 0 3 := fun t => c691 h h6 t _x38 h0 _x34 _x41
  have h8 : ¬ p true 2 3 := fun t => c4098 h t _x40 h5 h4 h7 _x34 _x41 _x38 h2 h6
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c4095 h h9 _x36 t _x8 _x7 h3 _x41 _x14 _x38 h2 h1 _x5 _x4 _x3 _x2
  have h11 : ¬ p true 1 2 := fun t => c4099 h t _x40 _x36 h4 _x34 _x7 _x41 h0 _x38 h2 h6 _x5 _x4
  have h12 : ¬ p true 3 4 := fun t => c4100 h t h11 _x36 h5 h4 h7 _x34 h0 _x38 h2 h6
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c70 h _x5 _x2 _x7 _x8 h13 t
  have h15 : ¬ p true 1 4 := fun t => c3066 h _x38 h4 h13 _x36 _x40 h2 _x34 _x41 h0 t _x7 _x5 _x4
  have h16 : ¬ p false 1 5 := fun t => c140 h _x5 _x4 h13 h9 _x7 t
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : ¬ p false 3 5 := fun t => c130 h _x5 _x4 h17 _x7 h9 t
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c4101 h t h18 h16 h14 h10 _x8 _x7 _x14 h1 _x4 _x3)
  have h20 : ¬ p false 4 6 := fun t => c192 h _x4 _x2 _x7 _x8 h19 t
  have h21 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 _x7 t h19 h13
  exact c1865 h h16 _x14 h18 h14 h1 h10 h21 h20
theorem c4103 (_x36 : p true 2 6) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c4097 h t _x8 _x34 _x7 h3 _x41 _x14 _x38 h2 h1 _x5 _x4 _x3 _x2)
  have h5 : ¬ p true 1 3 := fun t => c811 h h4 t _x38 h0 _x34 _x41
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h7 : ¬ p true 0 3 := fun t => c691 h h6 t _x38 h0 _x34 _x41
  have h8 : ¬ p true 4 5 := fun t => c4102 h t _x36 _x8 _x34 _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c70 h _x5 _x2 _x7 _x8 t h9
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 1 2 := fun t => c755 h h4 t _x34 h11 _x38 h2
  exact c4100 h h11 h12 _x36 h5 h4 h7 _x34 h0 _x38 h2 h6
theorem c4104 (_x16 : ¬ p false 3 4) (_x40 : p true 4 5) (_x15 : p false 2 6) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 _x7 _x15 t
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 3 6 := fun t => c2332 h h1 _x38 _x42 _x41 _x40 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c162 h _x4 _x1 _x8 h3 _x15 t
  have h5 : ¬ p false 1 4 := fun t => c248 h _x4 _x3 h3 _x15 _x7 t
  have h6 : ¬ p false 1 5 := fun t => c368 h _x5 _x3 h3 _x15 _x7 t
  have h7 : ¬ p false 3 5 := fun t => c270 h _x5 _x1 _x7 _x15 h3 t
  exact c1762 h h5 h4 _x16 h0 h6 _x14 h7 _x21
theorem c4105 (_x40 : p true 4 5) (_x8 : p false 1 3) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 6 := fun t => c4103 h t _x8 _x34 _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 _x7 h1 t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c4097 h t _x8 _x34 _x7 h6 _x41 _x14 _x38 h5 h4 _x5 _x4 _x3 _x2)
  have h8 : ¬ p true 1 3 := fun t => c811 h h7 t _x38 h3 _x34 _x41
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h10 : ¬ p true 0 3 := fun t => c691 h h9 t _x38 h3 _x34 _x41
  have h11 : ¬ p true 2 3 := fun t => c4098 h t _x40 h8 h7 h10 _x34 _x41 _x38 h5 h9
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c4104 h t _x40 h1 _x8 _x7 h6 _x41 _x14 _x38 h5 _x5 _x4 _x3 _x1)
  have h14 : ¬ p false 1 6 := fun t => c218 h _x4 _x2 h1 t _x8 h13
  have h15 : ¬ p false 4 5 := fun t => c70 h _x5 _x2 _x7 _x8 h13 t
  have h16 : ¬ p false 1 5 := fun t => c140 h _x5 _x4 h13 h12 _x7 t
  have h17 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 _x7 h1 t h13
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c1864 h h16 _x14 t h15 h4 h14 h17 h2)
  have h20 : ¬ p true 1 4 := fun t => c2371 h t h9 _x38 h18 _x40 _x41 h5
  have h21 : ¬ p false 1 4 := fun t => c74 h _x5 _x2 _x7 t h13 h19
  exact c9 h h21 h20
theorem c4106 (_x33 : p true 2 3) (_x37 : p true 3 4) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c635 h _x27 t _x34 _x37 _x38 _x42
  have h1 : ¬ p true 1 3 := fun t => c811 h _x32 t _x38 _x35 _x34 _x41
  have h2 : ¬ p true 0 3 := fun t => c691 h _x27 t _x38 _x35 _x34 _x41
  have h3 : ¬ p true 0 4 := fun t => c707 h _x27 t _x34 _x33 _x38 _x42
  have h4 : ¬ p true 1 4 := fun t => c827 h _x32 t _x34 _x33 _x38 _x42
  exact c2994 h h4 h1 h0 h3 h2 _x42 _x41 _x34 _x38 _x37 _x35 _x33
theorem c4107 (_x8 : p false 1 3) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c4097 h t _x8 _x34 _x7 h0 _x41 _x14 _x38 h2 h3 _x5 _x4 _x3 _x2)
  have h6 : ¬ p true 2 6 := fun t => c4103 h t _x8 _x34 _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c228 h _x4 _x3 _x8 _x7 h7 t
  have h9 : ¬ p true 4 5 := fun t => c4105 h t _x8 _x34 _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c72 h _x4 _x2 _x7 _x8 t h10
  have h12 : ¬ p false 2 4 := fun t => c106 h _x5 _x3 _x8 _x7 t h10
  have h13 : ¬ p false 3 4 := fun t => c70 h _x5 _x2 _x7 _x8 t h10
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c4106 h t h14 h5 _x34 _x41 h1 _x38 h2 h4
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 5 := fun t => c116 h _x4 _x3 h16 _x7 t h10
  have h18 : ¬ p false 1 4 := fun t => c114 h _x5 _x3 h16 _x7 t h10
  exact c1762 h h18 h12 h13 h8 h17 _x14 h11 h0
theorem c4108 (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x24 : ¬ p true 0 3) (_x34 : p true 2 4) (_x41 : p true 4 6) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) : False := by
  have h0 : ¬ p true 1 2 := fun t => c765 h _x29 t _x34 _x41 _x42 _x38
  have h1 : ¬ p true 0 5 := fun t => c735 h _x27 t _x38 _x33 _x34 _x41
  have h2 : ¬ p true 0 4 := fun t => c707 h _x27 t _x34 _x33 _x38 _x42
  have h3 : ¬ p true 1 5 := fun t => c793 h t _x29 _x33 _x34 _x41 _x42
  have h4 : ¬ p true 0 2 := fun t => c627 h _x27 t _x33 _x38 _x40 _x41
  exact c908 h h4 _x24 h2 h1 h0 _x30 h3 _x32
theorem c4109 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p true 1 6 := fun t => c811 h t _x29 _x38 h0 _x34 _x41
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h4 : ¬ p true 0 3 := fun t => c691 h h3 t _x38 h0 _x34 _x41
  have h5 : ¬ p true 1 4 := fun t => c813 h t _x29 _x38 h0 _x36 _x41
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p true 2 3 := fun t => c4108 h t h5 _x40 h1 _x29 h4 _x34 _x41 _x38 _x42 h3
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c114 h _x5 _x3 h8 _x7 h6 t
  have h10 : ¬ p false 4 6 := fun t => c236 h _x4 _x3 h8 _x7 h2 t
  have h11 : ¬ p false 3 6 := fun t => c4093 h t h8 h2 _x7 _x21 _x14 _x5 _x4 _x3 _x2
  have h12 : ¬ p false 3 5 := fun t => c130 h _x5 _x4 h6 _x7 h8 t
  have h13 : ¬ p false 2 6 := fun t => c240 h _x4 _x3 h8 t h2 h6
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c1863 h t _x14 h12 h9 _x6 h13 h11 h10)
  have h16 : ¬ p true 3 4 := fun t => c3184 h _x38 _x42 _x41 h14 _x36 _x40 t
  have h17 : ¬ p false 3 4 := fun t => c86 h _x5 _x2 h8 t h6 h15
  exact c16 h h17 h16
theorem c4110 (_x40 : p true 4 5) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 1 3 := fun t => c4107 h t _x34 _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h h1 t)
  have h3 : ¬ p true 1 6 := fun t => c811 h t h2 _x38 h0 _x34 _x41
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h8 : ¬ p true 2 6 := fun t => c4109 h t _x40 h2 _x34 _x7 h5 _x41 _x14 _x38 h6 h7 _x5 _x4 _x3 _x2
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 3 4 := fun t => c3713 h h4 t h2 _x41 h6 h9 h0 _x4 _x3 _x2 _x1
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c2332 h h11 _x38 h6 _x41 _x40 t
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c246 h _x4 _x3 h13 h4 _x7 t
  have h15 : ¬ p false 1 4 := fun t => c248 h _x4 _x3 h13 h9 _x7 t
  exact c3105 h _x38 h14 h15 h13 _x40 _x41 h0 h2 _x7 _x5 _x4 _x3 _x1
theorem c4111 (_x36 : p true 2 6) (_x19 : p false 4 5) (_x8 : ¬ p false 1 3) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : ¬ p true 1 6 := fun t => c811 h t h0 _x38 _x35 _x34 _x41
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c438 h _x5 _x2 _x7 h2 t _x19
  have h4 : ¬ p true 1 4 := fun t => c813 h t h0 _x38 _x35 _x36 _x41
  have h5 : ¬ p false 3 6 := fun t => c3124 h _x38 _x34 _x36 t _x19 _x41 _x35 h0 _x5 _x3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  have h8 : ¬ p false 2 6 := fun t => c458 h _x5 _x2 t h2 h6 _x19
  have h9 : ¬ p false 3 5 := fun t => c76 h _x3 _x2 _x7 h6 _x19 t
  have h10 : ¬ p false 2 3 := fun t => c114 h _x5 _x3 t _x7 h6 _x19
  have h11 : ¬ p true 1 5 := fun t => c823 h t h0 h7 _x41 _x34 _x35
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c1713 h _x8 h10 t h9 _x6 h8 h3 _x21)
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  exact c80 h _x3 _x2 _x7 h13 _x19 h12
theorem c4112 (_x34 : p true 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : ¬ p false 1 3 := fun t => c4107 h t _x34 _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c811 h t h5 _x38 h1 _x34 _x41
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c4110 h t _x34 _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 4 6 := fun t => c438 h _x5 _x2 _x7 h7 t h9
  have h11 : ¬ p true 2 6 := fun t => c4111 h t h9 h4 _x34 _x7 h0 _x41 h1 _x38 h3 _x5 _x3 _x2
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c3713 h h7 t h5 _x41 h2 h12 h1 _x4 _x3 _x2 _x1
  have h14 : ¬ p false 2 4 := fun t => c418 h _x5 _x1 h7 h12 t h9
  have h15 : ¬ p false 1 5 := fun t => c460 h _x4 _x2 h12 h7 t h9
  have h16 : ¬ p false 1 4 := fun t => c458 h _x5 _x2 h12 h7 t h9
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c1762 h h16 h14 h13 h10 h15 _x14 t h0)
  have h19 : ¬ p true 2 3 := fun t => c793 h h17 h5 t _x34 _x41 h2
  have h20 : ¬ p false 2 3 := fun t => c24 h _x4 _x1 _x7 t h18 h9
  exact c12 h h20 h19
theorem c4113 (_x11 : p false 1 6) (_x36 : p true 2 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c106 h _x5 _x3 _x8 _x7 _x13 t
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h2 : ¬ p false 3 5 := fun t => c134 h _x5 _x4 _x13 _x7 _x8 t
  have h3 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 _x7 _x13
  have h4 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 _x8
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c1970 h h3 h4 h2 t _x14 h0 _x6 _x4 _x3 _x8 _x13)
  have h7 : ¬ p true 3 4 := fun t => c3184 h _x38 _x42 _x41 h5 _x36 h1 t
  have h8 : ¬ p false 3 4 := fun t => c124 h _x5 _x3 t _x13 _x7 h6
  exact c16 h h8 h7
theorem c4114 (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h1 : ¬ p true 0 2 := fun t => c647 h h0 t _x35 _x38 _x37 _x41
  have h2 : ¬ p true 1 4 := fun t => c839 h _x32 t _x37 _x38 _x35 _x36
  have h3 : ¬ p true 0 4 := fun t => c719 h h0 t _x37 _x38 _x35 _x36
  have h4 : ¬ p true 1 2 := fun t => c767 h _x32 t _x35 _x38 _x37 _x41
  have h5 : ¬ p true 0 3 := fun t => c687 h h0 t _x37 _x40 _x35 _x36
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h7 : ¬ p false 2 3 := fun t => c1972 h _x1 _x6 _x13 _x4 _x3 t h6 _x8 _x7
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 0 5 := fun t => c731 h h0 t _x35 h8 _x37 _x41
  have h10 : ¬ p true 1 5 := fun t => c851 h _x32 t _x35 h8 _x37 _x41
  exact c911 h h1 h5 h3 h9 h4 _x29 h2 h10
theorem c4115 (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x8 : p false 1 3) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 5 := fun t => c134 h _x5 _x4 _x13 _x7 _x8 t
  have h1 : ¬ p false 4 5 := fun t => c106 h _x5 _x3 _x8 _x7 _x13 t
  have h2 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 _x16 _x13 _x7 t
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c2385 h h2 _x1 _x16 _x7 _x11 _x13 _x8 _x14 t _x3 _x4)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c4101 h t h0 h2 h1 _x11 _x8 _x7 _x14 _x6 _x4 _x3)
  exact c162 h _x4 _x1 _x8 h4 h3 _x13
theorem c4116 (_x36 : p true 2 6) (_x8 : p false 1 3) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4112 h t _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 4 5 := fun t => c106 h _x5 _x3 _x8 _x7 h1 t
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : ¬ p false 1 6 := fun t => c4113 h t _x36 _x8 h1 _x7 _x41 _x14 _x38 h5 h6 _x5 _x4 _x3 _x2
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p false 3 4 := fun t => c4115 h t h7 _x8 h1 _x7 _x14 h6 _x5 _x4 _x3 _x1
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 1 3 := fun t => c807 h h8 t h10 h3 h4 _x36
  exact c4114 h h10 h11 h8 _x36 h3 _x8 h1 _x7 _x41 h4 _x38 h6 _x4 _x3 _x1
theorem c4117 (_x8 : p false 1 3) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c4112 h t _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h5 : ¬ p false 4 5 := fun t => c106 h _x5 _x3 _x8 _x7 h1 t
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c4116 h t _x8 _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c232 h _x4 _x3 _x8 t h8 h1
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c4104 h t h6 h8 _x8 _x7 h2 _x41 _x14 _x38 h3 _x5 _x4 _x3 _x1)
  exact c4115 h h10 h9 _x8 h1 _x7 _x14 h4 _x5 _x4 _x3 _x1
theorem c4118 (_x37 : p true 3 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c785 h _x29 t _x36 _x41 _x40 _x38
  have h1 : ¬ p true 3 6 := fun t => c2093 h h0 _x36 _x37 _x38 t _x40 _x41 _x42
  have h2 : ¬ p true 1 6 := fun t => c807 h t _x29 _x37 _x40 _x35 _x36
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  exact c246 h _x4 _x3 h3 h4 _x7 _x13
theorem c4119 (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c246 h _x4 _x3 t _x11 _x7 _x13
  have h1 : ¬ p false 2 6 := fun t => c220 h _x3 _x2 t _x11 _x9 _x16
  have h2 : ¬ p false 4 6 := fun t => c200 h _x3 _x2 _x7 _x11 t _x16
  exact c1863 h _x10 _x14 _x17 _x19 _x6 h1 h0 h2
theorem c4120 (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x14 : ¬ p false 2 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 5 := fun t => c114 h _x5 _x3 _x12 _x7 _x9 t
  have h1 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 _x16 _x13 _x7 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c4008 h _x9 _x18 _x12 _x14 t _x11 _x7 _x13 _x6 _x5 _x3 _x1)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c1866 h h1 _x14 _x17 h0 _x6 _x11 t _x18)
  exact c152 h _x3 _x1 _x7 h3 h2 _x16
theorem c4121 (_x36 : p true 2 6) (_x40 : p true 4 5) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c4117 h t _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c4112 h t _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : ¬ p true 1 4 := fun t => c813 h t h1 _x38 h4 _x36 _x41
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p true 3 4 := fun t => c4118 h t _x36 _x40 h1 h3 _x7 _x41 h4 _x38 h5 _x4 _x3
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 h10 h3 _x7 t
  have h12 : ¬ p false 3 5 := fun t => c74 h _x5 _x2 _x7 h8 h10 t
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : ¬ p true 2 3 := fun t => c799 h h13 h1 t _x36 _x41 _x40
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c114 h _x5 _x3 h15 _x7 h8 t
  have h17 : ¬ p false 1 6 := fun t => c4119 h t h16 h12 h11 h10 h8 h3 _x7 _x14 h6 _x4 _x3 _x2
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c4120 h t h17 h15 h12 h10 h8 h3 _x7 _x14 h6 _x5 _x3 _x1)
  have h19 : ¬ p false 2 6 := fun t => c150 h _x4 _x1 _x7 t h18 h10
  have h20 : ¬ p false 4 6 := fun t => c196 h _x3 _x2 _x7 h8 t h18
  exact c1865 h h11 _x14 h12 h16 h6 h17 h19 h20
theorem c4122 (_x37 : p true 3 4) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x27 : p true 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 3 6 := fun t => c2332 h _x37 _x38 _x42 _x41 _x40 t
  have h3 : ¬ p true 1 2 := fun t => c777 h _x29 t _x35 _x42 _x41 _x37
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : ¬ p false 1 6 := fun t => c246 h _x4 _x3 h4 t _x7 h1
  have h6 : ¬ p false 1 5 := fun t => c368 h _x5 _x3 h4 h0 _x7 t
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h9 : ¬ p true 2 3 := fun t => c795 h h7 _x29 t _x35 _x40 _x41
  have h10 : ¬ p true 0 4 := fun t => c605 h _x27 t _x40 _x38 _x29 h7
  have h11 : ¬ p true 0 5 := fun t => c621 h _x27 t _x40 _x37 _x29 h7
  exact c3093 h h11 h10 h9 _x34 h7 h8 _x38 _x36 h3 _x40 _x41 _x29
theorem c4123 (_x40 : p true 4 5) (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c4117 h t _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h h0 t)
  have h2 : ¬ p true 2 4 := fun t => c4112 h t _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h6 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c4121 h t _x40 _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p true 3 4 := fun t => c4122 h t h8 _x40 h1 h2 _x7 _x41 h4 _x38 h5 h7 _x5 _x4 _x3
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 h11 h3 _x7 t
  have h13 : ¬ p false 3 5 := fun t => c26 h _x5 _x1 _x7 h3 h11 t
  have h14 : ¬ p false 4 6 := fun t => c152 h _x3 _x1 _x7 h9 t h11
  have h15 : ¬ p false 1 6 := fun t => c180 h _x3 _x1 t h9 h3 h11
  have h16 : ¬ p false 3 6 := fun t => c150 h _x4 _x1 _x7 h9 t h11
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c1864 h h12 _x14 h13 t h6 h15 h16 h14)
  have h19 : ¬ p true 2 3 := fun t => c795 h h17 h1 t h4 _x40 _x41
  have h20 : ¬ p false 2 3 := fun t => c22 h _x5 _x1 _x7 t h11 h18
  exact c12 h h20 h19
theorem c4124 (_x11 : p false 1 6) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x19 : p false 4 5) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 6 := fun t => c418 h _x5 _x1 _x11 t _x13 _x19
  have h1 : ¬ p false 4 6 := fun t => c438 h _x5 _x2 _x7 _x11 t _x19
  exact c1713 h _x8 _x12 _x16 _x17 _x6 h0 h1 _x21
theorem c4125 (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x19 : p false 4 5) (_x8 : ¬ p false 1 3) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h2 : ¬ p true 1 5 := fun t => c809 h t h0 h1 _x41 _x36 _x35
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c4124 h t _x16 _x12 _x17 _x19 _x8 _x13 _x7 _x21 _x6 _x5 _x2 _x1
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c1714 h _x8 _x12 _x16 _x17 _x6 h4 t _x21)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c1715 h _x8 _x12 _x16 _x17 _x6 h4 t _x21)
  exact c488 h _x5 _x4 h5 h6 _x7 h3
theorem c4126 (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h0 h1 t
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c813 h t h3 _x38 _x35 _x36 _x41
  have h8 : ¬ p true 0 1 := fun t => c279 h h6 t h3 _x38 _x35 _x36
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h10 : ¬ p false 2 3 := fun t => c114 h _x5 _x3 t _x7 h9 h1
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c4125 h t h10 _x36 h2 h1 _x8 h0 _x7 _x21 _x41 _x35 h5 _x5 _x4 _x2 _x1)
  have h13 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 h12 h0 _x7 t
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c351 h h6 t h3 h14 _x35 _x36
  have h16 : ¬ p true 3 4 := fun t => c809 h h14 h3 t _x41 _x36 _x35
  have h17 : ¬ p true 0 2 := fun t => c323 h h6 t h11 h3 h14 h4
  have h18 : ¬ p true 0 5 := fun t => c373 h h6 t h14 h3 h11 _x36
  exact c1061 h h8 h17 h15 h18 h7 _x34 h16 _x40
theorem c4127 (_x16 : ¬ p false 3 4) (_x11 : ¬ p false 1 6) (_x20 : ¬ p false 4 6) (_x36 : ¬ p true 2 6) (_x17 : ¬ p false 3 5) (_x19 : p false 4 5) (_x8 : ¬ p false 1 3) (_x34 : ¬ p true 2 4) (_x7 : p false 1 2) (_x21 : ¬ p false 5 6) (_x41 : p true 4 6) (_x35 : p true 2 5) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x6 : ¬ p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p false 3 6 := fun t => c698 h _x5 _x3 t h1 h0 _x19
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h _x6 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c1714 h _x8 t _x16 _x17 _x6 _x11 _x20 _x21)
  have h9 : ¬ p true 1 2 := fun t => c777 h h5 t _x35 _x42 _x41 h7
  have h10 : ¬ p false 1 4 := fun t => c114 h _x5 _x3 h8 _x7 t _x19
  have h11 : ¬ p false 1 5 := fun t => c116 h _x4 _x3 h8 _x7 t _x19
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : ¬ p true 2 3 := fun t => c797 h h12 h5 t _x35 _x42 _x41
  have h15 : ¬ p true 0 1 := fun t => c515 h h6 t h12 h7 _x38 _x42
  exact c3122 h h15 h7 h5 h9 h14 h13 h12 _x36 _x42 h4 _x34 h3 _x41
theorem c4128 (_x7 : p false 1 2) (_x41 : p true 4 6) (_x14 : ¬ p false 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 5 6 := fun t => c4089 h t _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c4079 h t _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p false 0 6 := fun t => c3956 h t _x5 _x1 _x2 _x4 _x3
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c6 h h3 t)
  have h5 : ¬ p true 2 4 := fun t => c4112 h t _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c4117 h t _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c8 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c4123 h t _x7 _x41 _x14 _x38 _x5 _x4 _x3 _x2 _x1
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c28 h _x3 _x1 _x7 h6 h10 t
  have h12 : ¬ p true 2 6 := fun t => c4126 h t h9 h7 h5 _x7 h0 _x41 h1 _x38 _x5 _x4 _x3 _x2 _x1
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c390 h _x5 _x1 _x7 h13 t h10
  have h15 : ¬ p false 1 6 := fun t => c418 h _x5 _x1 t h13 h6 h10
  have h16 : ¬ p false 3 6 := fun t => c698 h _x5 _x3 t h13 h6 h10
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h18 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h19 : ¬ p true 0 2 := fun t => c335 h h4 t h1 _x38 h8 h17
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c4127 h t h15 h14 h12 h11 h10 h7 h5 _x7 h0 _x41 h1 _x38 h2 h3 _x5 _x4 _x3)
  have h21 : ¬ p false 1 5 := fun t => c124 h _x5 _x3 h20 h6 _x7 t
  have h22 : ¬ p false 2 3 := fun t => c22 h _x5 _x1 _x7 t h20 h10
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : ¬ p true 0 1 := fun t => c287 h h4 t h23 h1 h24 h18
  have h26 : ¬ p true 0 3 := fun t => c359 h h4 t h24 h1 h23 h17
  have h27 : ¬ p true 1 4 := fun t => c797 h t h8 h24 h1 h2 _x41
  have h28 : ¬ p true 0 5 := fun t => c377 h h4 t h1 h24 h8 h17
  have h29 : ¬ p true 3 4 := fun t => c851 h h17 h23 h1 h24 t _x41
  exact c1061 h h25 h19 h26 h28 h27 h5 h29 h9
end A5.SevenCert
