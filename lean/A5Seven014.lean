import A5Seven013
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c3326 (_x25 : ¬ p true 0 4) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3325 h t _x25 _x22 _x39 _x40 _x41 _x30 _x42 _x38 _x32 _x28)
  have h1 : ¬ p true 0 3 := fun t => c111 h h0 t _x29 _x30 _x34 _x35
  have h2 : ¬ p true 0 2 := fun t => c83 h h0 t _x33 _x29 _x30 _x40
  exact c1158 h _x22 h2 h1 _x25 _x32 _x39 _x41 _x42
theorem c3327 (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3326 h t _x22 _x33 _x39 _x40 _x41 _x30 _x42 _x38 _x29 _x32 _x34 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c133 h t h0 _x30 _x29 _x33 _x35
  have h2 : ¬ p true 0 2 := fun t => c103 h h0 t _x35 _x38 _x29 _x30
  have h3 : ¬ p true 0 3 := fun t => c109 h h0 t _x29 _x28 _x35 _x40
  exact c1153 h _x22 h2 h3 h1 _x32 _x39 _x41 _x42
theorem c3328 (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3327 h t _x33 _x28 _x39 _x40 _x41 _x30 _x42 _x38 _x29 _x32 _x34 _x35)
  have h1 : ¬ p true 0 3 := fun t => c55 h t h0 _x30 _x40 _x35 _x33
  have h2 : ¬ p true 0 4 := fun t => c37 h t h0 _x29 _x33 _x35 _x40
  have h3 : ¬ p true 0 5 := fun t => c39 h t h0 _x29 _x37 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c57 h t h0 _x30 _x40 _x38 _x33
  exact c1138 h h4 h1 h2 h3 _x32 _x39 _x41 _x42
theorem c3329 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3148 h t _x22 _x32 _x38 _x31 _x42 _x39 _x34 _x30 _x41 _x35 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c3321 h t _x22 _x39 _x41 _x40 _x31 _x37 _x42 _x29 _x32 _x34 _x35 _x28)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c3149 h t h0 _x22 _x32 _x37 _x31 _x42 _x39 _x41 _x35 _x29)
  exact c135 h h2 h1 _x34 _x28 _x29 _x38
theorem c3330 (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3329 h t _x31 _x39 _x40 _x37 _x41 _x30 _x42 _x38 _x29 _x32 _x34 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c61 h t h0 _x31 _x35 _x34 _x37
  have h2 : ¬ p true 0 4 := fun t => c43 h t h0 _x29 _x38 _x35 _x34
  have h3 : ¬ p true 0 5 := fun t => c39 h t h0 _x29 _x37 _x34 _x35
  have h4 : ¬ p true 0 2 := fun t => c41 h t h0 _x29 _x37 _x40 _x35
  exact c1138 h h4 h1 h2 h3 _x32 _x39 _x41 _x42
theorem c3331 (_x40 : p true 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 4 6 := fun t => c813 h _x30 _x29 _x38 _x35 _x36 t
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p true 3 6 := fun t => c821 h _x30 _x29 t _x36 _x35 _x40
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p true 2 3 := fun t => c3328 h t h2 _x40 _x37 h0 _x30 _x42 _x38 _x29 _x32 _x34 _x35 _x28
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c328 h _x5 _x2 h5 h3 h1 t
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  exact c3330 h h7 h2 _x28 _x40 _x37 h0 _x30 _x42 _x38 _x29 _x32 _x34 _x35
theorem c3332 (_x10 : p false 1 5) (_x17 : ¬ p false 3 5) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x13 : ¬ p false 2 4) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 _x10 _x19 _x20 t
  have h1 : ¬ p false 2 6 := fun t => c412 h _x2 _x1 _x10 _x19 _x20 t
  exact c1412 h _x7 _x13 _x14 h1 _x8 _x16 _x17 h0
theorem c3333 (_x37 : p true 3 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 6 := fun t => c813 h _x30 _x29 _x38 _x35 _x36 t
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 4 5 := fun t => c3331 h t _x37 _x30 _x42 _x38 _x29 _x32 _x34 _x36 _x35 h4 _x5 _x2
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 5 := fun t => c424 h _x2 _x1 h3 h1 h6 t
  have h8 : ¬ p false 2 4 := fun t => c428 h _x2 _x1 h3 h2 h6 t
  have h9 : ¬ p false 1 3 := fun t => c558 h _x5 _x3 t h3 h1 h6
  have h10 : ¬ p false 3 4 := fun t => c548 h _x3 _x1 h3 h2 h6 t
  have h11 : ¬ p false 3 5 := fun t => c544 h _x3 _x1 h3 h1 h6 t
  have h12 : ¬ p false 1 5 := fun t => c3332 h t h11 h10 h9 h8 h7 h6 h1 _x7 _x3 _x2 _x1
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c833 h h13 _x30 _x34 _x36 t _x38
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c632 h _x4 _x2 t h15 h2 h6
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c3293 h t h0 h13 h14 h17 _x42 _x30 _x37 _x38 _x32 _x34 _x35 h4)
  have h19 : ¬ p true 0 3 := fun t => c61 h t h18 h13 _x35 _x34 _x37
  have h20 : ¬ p true 0 4 := fun t => c63 h t h18 h13 _x38 h17 _x34
  have h21 : ¬ p true 0 5 := fun t => c39 h t h18 _x29 _x37 _x34 _x35
  have h22 : ¬ p true 0 2 := fun t => c53 h t h18 _x30 _x37 _x38 _x35
  exact c1138 h h22 h19 h20 h21 _x32 h14 h0 _x42
theorem c3334 (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c3318 h t _x32 _x34 _x36 _x35 h0 _x6 _x5 _x4 _x3 _x2)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 1 4 := fun t => c3324 h t _x42 _x38 _x32 _x34 _x36 _x35 h0 _x6 _x5 _x4 _x3 _x2
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 4 6 := fun t => c813 h h6 h1 _x38 _x35 _x36 t
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 3 4 := fun t => c3333 h t h6 _x42 _x38 h1 _x32 _x34 _x36 _x35 h0 _x5 _x4 _x3 _x2 _x1
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c548 h _x3 _x1 h2 h4 t h10
  have h12 : ¬ p false 2 3 := fun t => c624 h _x5 _x2 t h10 h8 h4
  have h13 : ¬ p false 1 5 := fun t => c568 h _x5 _x3 h10 h8 h2 t
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h17 : ¬ p true 3 6 := fun t => c821 h h6 h1 t _x36 _x35 h14
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c3327 h t h15 h3 h17 h14 h7 h6 _x42 _x38 h1 _x32 _x34 _x35)
  have h19 : ¬ p true 0 3 := fun t => c55 h t h18 h6 h14 _x35 h15
  have h20 : ¬ p true 0 4 := fun t => c63 h t h18 h16 _x38 h15 _x34
  have h21 : ¬ p true 0 5 := fun t => c35 h t h18 h1 h15 _x34 h14
  have h22 : ¬ p true 0 2 := fun t => c57 h t h18 h6 h14 _x38 h15
  exact c1138 h h22 h19 h20 h21 _x32 h17 h7 _x42
theorem c3335 (_x40 : p true 4 5) (_x20 : p false 4 6) (_x9 : p false 1 4) (_x42 : p true 5 6) (_x29 : p true 1 3) (_x11 : p false 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 3 4 := fun t => c789 h _x29 h0 _x36 _x42 _x40 t
  have h2 : ¬ p true 3 6 := fun t => c761 h _x29 h0 _x34 _x40 _x42 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : ¬ p false 2 6 := fun t => c220 h _x3 _x2 t _x11 _x9 h3
  have h6 : ¬ p false 5 6 := fun t => c564 h _x5 _x3 h3 _x9 _x11 t
  have h7 : ¬ p false 3 5 := fun t => c616 h _x6 _x5 t h3 _x9 _x11
  have h8 : ¬ p false 2 3 := fun t => c206 h _x6 _x2 t h3 _x9 _x11
  have h9 : ¬ p false 1 5 := fun t => c568 h _x5 _x3 h3 _x20 _x11 t
  have h10 : ¬ p false 2 4 := fun t => c212 h _x3 _x2 t _x9 _x11 h4
  have h11 : ¬ p false 4 5 := fun t => c578 h _x5 _x3 h4 _x11 _x9 t
  exact c1512 h _x7 h8 h10 h5 h9 h7 h11 h6
theorem c3336 (_x10 : p false 1 5) (_x17 : ¬ p false 3 5) (_x19 : p false 4 5) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c558 h _x5 _x3 t _x11 _x20 _x19
  have h1 : ¬ p false 2 5 := fun t => c424 h _x2 _x1 _x11 _x20 _x19 t
  have h2 : ¬ p false 3 4 := fun t => c568 h _x5 _x3 t _x20 _x11 _x10
  have h3 : ¬ p false 2 4 := fun t => c448 h _x5 _x2 t _x20 _x11 _x10
  exact c3332 h _x10 _x17 h2 h0 h3 h1 _x19 _x20 _x7 _x3 _x2 _x1
theorem c3337 (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1058 h _x22 _x23 t _x26 _x30 _x37 _x40 _x41)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1048 h _x22 _x23 _x26 t _x30 _x37 _x40 _x41)
  exact c351 h h1 h0 _x29 _x31 _x35 _x36
theorem c3338 (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3337 h t _x26 _x22 _x37 _x31 _x40 _x41 _x30 _x29 _x36 _x35)
  have h1 : ¬ p true 0 6 := fun t => c323 h t h0 _x33 _x29 _x31 _x42
  have h2 : ¬ p true 0 3 := fun t => c345 h t h0 _x36 _x42 _x31 _x29
  exact c1043 h _x22 h2 _x26 h1 _x30 _x37 _x40 _x41
theorem c3339 (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3338 h t _x22 _x33 _x37 _x31 _x40 _x41 _x30 _x42 _x29 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  have h2 : ¬ p true 0 2 := fun t => c343 h h0 t _x36 _x39 _x29 _x31
  have h3 : ¬ p true 0 6 := fun t => c373 h t h0 _x31 _x29 _x33 _x36
  exact c1053 h _x22 h2 h1 h3 _x30 _x37 _x40 _x41
theorem c3340 (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x29 : p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3339 h t _x33 _x37 _x31 _x39 _x40 _x41 _x30 _x42 _x29 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 _x39 _x42 _x35
  have h2 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h3 : ¬ p true 0 6 := fun t => c275 h t h0 _x29 _x33 _x35 _x42
  have h4 : ¬ p true 0 3 := fun t => c289 h t h0 _x31 _x35 _x36 _x39
  exact c1038 h h1 h4 h2 h3 _x30 _x37 _x40 _x41
theorem c3341 (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c3318 h t _x32 _x34 _x36 _x35 h0 _x6 _x5 _x4 _x3 _x2)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c3334 h t _x38 _x32 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 1 4 := fun t => c817 h t h1 _x38 h4 _x36 _x34
  have h6 : ¬ p true 4 6 := fun t => c765 h h1 h3 _x34 t h4 _x38
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h9 : ¬ p true 4 5 := fun t => c3335 h t h8 h7 h4 h1 h2 _x34 _x36 h0 _x6 _x5 _x3 _x2
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 3 6 := fun t => c578 h _x5 _x3 t h2 h7 h10
  have h12 : ¬ p false 3 5 := fun t => c574 h _x6 _x3 t h10 h7 h2
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h14 : ¬ p false 1 5 := fun t => c3336 h t h12 h10 h8 h2 h0 _x5 _x3 _x2 _x1
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c805 h h15 h1 t _x34 _x36 h4
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c206 h _x6 _x2 t h17 h7 h2
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  exact c3340 h h19 h16 h3 h15 h13 h9 h6 h5 h4 h1 _x36 _x35
theorem c3342 (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c572 h _x4 _x3 _x17 _x10 _x11 t
  have h1 : ¬ p false 2 6 := fun t => c340 h _x3 _x2 t _x11 _x10 _x17
  exact c1462 h _x7 _x12 _x14 h1 _x9 _x16 _x19 h0
theorem c3343 (_x40 : p true 4 5) (_x42 : ¬ p true 5 6) (_x17 : p false 3 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 2 3 := fun t => c308 h _x2 _x1 h0 h1 _x17 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p false 3 4 := fun t => c546 h _x4 _x1 h0 h1 _x17 t
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 1 4 := fun t => c576 h _x4 _x3 _x17 h1 h0 t
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 6 := fun t => c821 h h7 _x29 t _x36 _x35 _x40
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c540 h _x4 _x1 h0 h10 _x17 t
  have h12 : ¬ p false 2 5 := fun t => c304 h _x2 _x1 h0 h10 _x17 t
  have h13 : ¬ p false 1 5 := fun t => c3342 h t h12 h11 h2 h4 h6 _x17 h0 _x7 _x4 _x3 _x2
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 4 6 := fun t => c809 h h14 _x29 h5 t _x36 _x35
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c3322 h t h3 h9 h15 _x40 h14 h5 _x42 _x29 _x32 _x34 _x35 h8)
  have h17 : ¬ p true 0 3 := fun t => c55 h t h16 h7 _x40 _x35 h3
  have h18 : ¬ p true 0 4 := fun t => c59 h t h16 h14 _x35 h3 h5
  have h19 : ¬ p true 0 5 := fun t => c39 h t h16 _x29 h5 _x34 _x35
  have h20 : ¬ p true 0 2 := fun t => c41 h t h16 _x29 h5 _x40 _x35
  exact c1138 h h20 h17 h18 h19 _x32 h9 h15 _x42
theorem c3344 (_x24 : p true 0 3) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 6 := fun t => c231 h t _x24 _x29 _x30 _x34 _x36
  have h1 : ¬ p true 0 4 := fun t => c249 h t _x24 _x39 _x36 _x28 _x30
  exact c1098 h _x22 _x23 h1 h0 _x31 _x38 _x40 _x42
theorem c3345 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 0 3 := fun t => c3344 h t _x23 _x22 _x31 _x39 _x40 _x30 _x42 _x38 _x29 _x34 _x36 _x28
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1103 h _x22 _x23 h0 t _x31 _x38 _x40 _x42)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c1108 h _x22 _x23 h0 t _x31 _x38 _x40 _x42)
  exact c259 h h1 h2 _x37 _x29 _x28 _x36
theorem c3346 (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3345 h t _x22 _x31 _x39 _x40 _x37 _x30 _x42 _x38 _x29 _x34 _x36 _x28)
  have h1 : ¬ p true 0 6 := fun t => c203 h t h0 _x33 _x29 _x30 _x41
  have h2 : ¬ p true 0 3 := fun t => c225 h t h0 _x36 _x41 _x30 _x29
  have h3 : ¬ p true 0 4 := fun t => c223 h t h0 _x36 _x39 _x29 _x30
  exact c1093 h _x22 h2 h3 h1 _x31 _x38 _x40 _x42
theorem c3347 (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3346 h t _x31 _x39 _x41 _x40 _x33 _x37 _x30 _x42 _x38 _x29 _x34 _x36 _x28)
  have h1 : ¬ p true 0 3 := fun t => c175 h t h0 _x30 _x41 _x36 _x33
  have h2 : ¬ p true 0 6 := fun t => c167 h t h0 _x30 _x34 _x33 _x39
  have h3 : ¬ p true 0 4 := fun t => c157 h t h0 _x29 _x33 _x36 _x41
  have h4 : ¬ p true 0 2 := fun t => c177 h t h0 _x30 _x41 _x39 _x33
  exact c1088 h h4 h1 h3 h2 _x31 _x38 _x40 _x42
theorem c3348 (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p false 1 4 := fun t => c576 h _x4 _x3 h0 h3 h1 t
  have h5 : ¬ p false 3 4 := fun t => c546 h _x4 _x1 h1 h3 h0 t
  have h6 : ¬ p false 2 3 := fun t => c308 h _x2 _x1 h1 h3 h0 t
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h5 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : ¬ p true 4 5 := fun t => c3343 h t _x42 h0 _x29 _x32 _x34 _x36 _x35 _x7 _x4 _x3 _x2 _x1
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : ¬ p false 4 6 := fun t => c544 h _x3 _x1 h1 t h11 h0
  have h13 : ¬ p false 3 6 := fun t => c540 h _x4 _x1 h1 t h0 h11
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h13 t)
  have h16 : ¬ p true 1 5 := fun t => c809 h t _x29 h8 h14 _x36 _x35
  exact c3347 h h16 h15 h2 h14 h10 h9 h8 h7 _x42 _x38 _x29 _x34 _x36
theorem c3350 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1002 h _x22 _x23 _x25 t _x33 _x37 _x38 _x39)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1007 h _x22 _x23 _x25 t _x33 _x37 _x38 _x39)
  exact c495 h h0 h1 _x35 _x28 _x30 _x41
theorem c3351 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3350 h t _x23 _x22 _x33 _x39 _x30 _x37 _x41 _x38 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c471 h t h0 _x30 _x31 _x35 _x36
  have h2 : ¬ p true 0 5 := fun t => c489 h t h0 _x41 _x36 _x28 _x31
  exact c997 h _x22 _x23 h2 h1 _x33 _x37 _x38 _x39
theorem c3352 (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3351 h t _x22 _x33 _x39 _x31 _x30 _x37 _x41 _x38 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c451 h t h0 _x35 _x31 _x30 _x41
  have h2 : ¬ p true 0 5 := fun t => c463 h t h0 _x36 _x41 _x30 _x31
  have h3 : ¬ p true 0 4 := fun t => c465 h t h0 _x36 _x42 _x31 _x30
  exact c992 h _x22 h3 h2 h1 _x33 _x37 _x38 _x39
theorem c3353 (_x41 : p true 4 6) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x11 : p false 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : ¬ p true 3 4 := fun t => c777 h _x29 _x28 _x35 _x42 _x41 t
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 1 4 := fun t => c616 h _x6 _x5 h0 h2 t _x11
  have h4 : ¬ p false 1 5 := fun t => c598 h _x6 _x4 h2 h0 t _x11
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : ¬ p true 3 6 := fun t => c825 h h5 _x29 t _x42 _x35 _x34
  have h8 : ¬ p true 2 3 := fun t => c797 h h5 _x29 t _x35 _x42 _x41
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p false 4 5 := fun t => c538 h _x5 _x1 _x11 h9 h2 t
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c3352 h t h8 h7 h6 h5 h1 _x41 _x42 _x38 _x36 _x35 _x28)
  have h13 : ¬ p true 0 2 := fun t => c401 h t h12 h5 h11 _x42 _x36
  have h14 : ¬ p true 0 6 := fun t => c411 h t h12 h6 h11 _x34 _x36
  have h15 : ¬ p true 0 4 := fun t => c415 h t h12 h6 _x42 _x36 _x34
  have h16 : ¬ p true 0 5 := fun t => c403 h t h12 h5 _x41 _x36 _x35
  exact c987 h h13 h15 h16 h14 h8 h1 _x38 h7
theorem c3354 (_x32 : ¬ p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c3318 h t _x32 _x34 _x36 _x35 h0 _x6 _x5 _x4 _x3 _x2)
  have h4 : ¬ p true 3 5 := fun t => c3341 h t _x32 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c3348 h t h4 h3 _x32 _x34 _x36 _x35 h0 _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 4 6 := fun t => c3353 h t h6 h4 h3 h2 _x34 _x36 _x35 h1 _x6 _x5 _x4 _x1
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c544 h _x3 _x1 h2 h8 t h5
  have h10 : ¬ p false 3 4 := fun t => c542 h _x5 _x1 h2 h8 t h5
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  exact c789 h h3 h1 _x36 h6 h11 h12
theorem c3355 (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3299 h t _x22 _x33 _x41 _x31 _x39 _x30 _x37 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 2 := fun t => c453 h h0 t _x35 _x31 _x32 _x41
  have h2 : ¬ p true 0 6 := fun t => c479 h t h0 _x34 _x35 _x31 _x32
  have h3 : ¬ p true 0 5 := fun t => c481 h t h0 _x34 _x36 _x32 _x31
  exact c1000 h _x22 h1 h3 h2 _x29 _x33 _x37 _x39
theorem c3356 (_x41 : p true 4 6) (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 3 4 := fun t => c767 h _x32 _x28 _x35 _x38 t _x41
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 h0 h2 t _x21
  have h4 : ¬ p false 1 5 := fun t => c594 h _x6 _x4 h2 h0 t _x21
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : ¬ p true 3 6 := fun t => c759 h _x32 _x28 _x34 h5 _x38 t
  have h8 : ¬ p true 2 3 := fun t => c747 h _x32 _x28 t _x38 h5 _x41
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p false 1 4 := fun t => c588 h _x5 _x4 t h0 h9 _x21
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c3355 h t h11 h8 h7 h6 h1 _x41 _x29 _x32 _x34 _x36 _x35)
  have h13 : ¬ p true 0 6 := fun t => c411 h t h12 h6 h5 _x34 _x36
  have h14 : ¬ p true 0 4 := fun t => c421 h t h12 _x32 _x36 _x35 h5
  have h15 : ¬ p true 0 5 := fun t => c403 h t h12 h11 _x41 _x36 _x35
  have h16 : ¬ p true 0 2 := fun t => c425 h t h12 _x32 _x41 h5 _x35
  exact c990 h h16 h14 h15 h13 _x29 h8 h1 h7
theorem c3357 (_x38 : p true 3 5) (_x29 : ¬ p true 1 3) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 4 6 := fun t => c3356 h t _x38 _x29 _x21 _x32 _x34 _x36 _x35 _x28 _x6 _x5 _x4 _x1
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 1 4 := fun t => c552 h _x5 _x3 h0 t h2 _x21
  have h4 : ¬ p false 3 4 := fun t => c504 h _x5 _x1 h0 t h2 _x21
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  exact c839 h _x32 h5 h6 _x38 _x35 _x36
theorem c3358 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1108 h _x22 _x23 t _x25 _x31 _x38 _x40 _x42)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1098 h _x22 _x23 _x25 t _x31 _x38 _x40 _x42)
  exact c239 h h1 h0 _x33 _x34 _x30 _x32
theorem c3359 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3358 h t _x23 _x22 _x33 _x40 _x31 _x30 _x38 _x42 _x32 _x34)
  have h1 : ¬ p true 0 3 := fun t => c241 h h0 t _x33 _x36 _x32 _x30
  have h2 : ¬ p true 0 6 := fun t => c251 h t h0 _x30 _x28 _x33 _x39
  exact c1103 h _x22 _x23 h1 h2 _x31 _x38 _x40 _x42
theorem c3360 (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x31 : ¬ p true 1 5) (_x39 : p true 3 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3359 h t _x22 _x33 _x40 _x31 _x39 _x30 _x38 _x42 _x32 _x34 _x36 _x28)
  have h1 : ¬ p true 0 6 := fun t => c207 h t h0 _x33 _x37 _x30 _x32
  have h2 : ¬ p true 0 4 := fun t => c209 h t h0 _x33 _x39 _x32 _x30
  have h3 : ¬ p true 0 3 := fun t => c221 h t h0 _x36 _x32 _x30 _x37
  exact c1093 h _x22 h3 h2 h1 _x31 _x38 _x40 _x42
theorem c3361 (_x39 : p true 3 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x8 : p false 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x2 : p false 0 2) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 1 5 := fun t => c841 h t _x30 _x37 _x39 _x36 _x35
  have h2 : ¬ p true 4 5 := fun t => c771 h _x32 _x28 _x35 t _x37 _x39
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h4 : ¬ p false 2 3 := fun t => c322 h _x6 _x2 t _x8 h3 h0
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c3360 h t h5 h2 h1 _x39 _x37 _x30 _x38 _x42 _x32 _x34 _x36 _x28)
  have h7 : ¬ p true 0 3 := fun t => c175 h t h6 _x30 _x41 _x36 h5
  have h8 : ¬ p true 0 6 := fun t => c167 h t h6 _x30 _x34 h5 _x39
  have h9 : ¬ p true 0 4 := fun t => c179 h t h6 _x32 _x36 h5 _x37
  have h10 : ¬ p true 0 2 := fun t => c177 h t h6 _x30 _x41 _x39 h5
  exact c1088 h h10 h7 h9 h8 h1 _x38 h2 _x42
theorem c3362 (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x9 : ¬ p false 1 4) (_x8 : p false 1 3) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c594 h _x6 _x4 t _x8 _x10 _x21
  have h1 : ¬ p false 2 3 := fun t => c322 h _x6 _x2 t _x8 _x10 _x21
  exact c3290 h _x10 _x18 _x9 h1 _x14 h0 _x19 _x21 _x8 _x7 _x5 _x4 _x3 _x2
theorem c3363 (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3306 h t _x22 _x33 _x31 _x39 _x30 _x41 _x40 _x38 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 2 := fun t => c453 h h0 t _x35 _x31 _x32 _x41
  have h2 : ¬ p true 0 6 := fun t => c479 h t h0 _x34 _x35 _x31 _x32
  have h3 : ¬ p true 0 5 := fun t => c481 h t h0 _x34 _x36 _x32 _x31
  exact c999 h _x22 h1 h3 h2 _x29 _x33 _x38 _x39
theorem c3364 (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3363 h t _x33 _x31 _x40 _x39 _x41 _x30 _x38 _x29 _x32 _x34 _x36 _x35)
  have h1 : ¬ p true 0 6 := fun t => c411 h t h0 _x31 _x40 _x34 _x36
  have h2 : ¬ p true 0 4 := fun t => c421 h t h0 _x32 _x36 _x35 _x40
  have h3 : ¬ p true 0 5 := fun t => c403 h t h0 _x30 _x41 _x36 _x35
  have h4 : ¬ p true 0 2 := fun t => c425 h t h0 _x32 _x41 _x40 _x35
  exact c989 h h4 h2 h3 h1 _x29 _x33 _x38 _x39
theorem c3365 (_x37 : p true 3 4) (_x29 : ¬ p true 1 3) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c3354 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 5 := fun t => c3357 h t _x29 h0 h4 _x34 _x36 _x35 h3 _x6 _x5 _x4 _x3 _x1
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c508 h _x4 _x1 h1 h6 h0 t
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c586 h _x6 _x4 t h1 h6 h0
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c3361 h t _x37 h8 h10 h5 h1 _x42 h4 _x34 _x36 _x35 h3 _x6 _x2
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c512 h _x4 _x1 h1 h12 h0 t
  have h14 : ¬ p false 2 5 := fun t => c284 h _x2 _x1 h1 h12 h0 t
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : ¬ p false 1 5 := fun t => c3362 h t h14 h13 h12 h9 h1 h0 h2 _x6 _x5 _x4 _x3 _x2
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c861 h h4 h17 h15 _x37 t _x36
  exact c3364 h h18 h17 _x35 h15 h11 h8 h10 h5 _x29 h4 _x34 _x36
theorem c3366 (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3311 h t _x22 _x33 _x30 _x31 _x37 _x41 _x38 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 2 := fun t => c453 h h0 t _x35 _x31 _x32 _x41
  have h2 : ¬ p true 0 6 := fun t => c479 h t h0 _x34 _x35 _x31 _x32
  have h3 : ¬ p true 0 5 := fun t => c481 h t h0 _x34 _x36 _x32 _x31
  exact c1001 h _x22 h1 h3 h2 _x29 _x33 _x37 _x38
theorem c3367 (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3366 h t _x33 _x31 _x37 _x41 _x30 _x38 _x29 _x32 _x34 _x36 _x35)
  have h1 : ¬ p true 0 6 := fun t => c411 h t h0 _x31 _x40 _x34 _x36
  have h2 : ¬ p true 0 4 := fun t => c421 h t h0 _x32 _x36 _x35 _x40
  have h3 : ¬ p true 0 5 := fun t => c403 h t h0 _x30 _x41 _x36 _x35
  have h4 : ¬ p true 0 2 := fun t => c425 h t h0 _x32 _x41 _x40 _x35
  exact c991 h h4 h2 h3 h1 _x29 _x33 _x37 _x38
theorem c3368 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3315 h t _x22 _x39 _x30 _x31 _x37 _x41 _x38 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 2 := fun t => c453 h h0 t _x35 _x31 _x32 _x41
  have h2 : ¬ p true 0 6 := fun t => c479 h t h0 _x34 _x35 _x31 _x32
  have h3 : ¬ p true 0 5 := fun t => c481 h t h0 _x34 _x36 _x32 _x31
  exact c998 h _x22 h1 h3 h2 _x29 _x37 _x38 _x39
theorem c3369 (_x31 : p true 1 5) (_x40 : p true 4 5) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c3367 h t _x31 _x40 _x37 _x41 _x30 _x38 _x29 _x32 _x34 _x36 _x35)
  have h1 : ¬ p true 3 6 := fun t => c843 h _x32 _x30 _x40 _x35 h0 t
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3368 h t h1 _x31 _x37 _x41 _x30 _x38 _x29 _x32 _x34 _x36 _x35)
  have h3 : ¬ p true 0 6 := fun t => c411 h t h2 _x31 _x40 _x34 _x36
  have h4 : ¬ p true 0 4 := fun t => c421 h t h2 _x32 _x36 _x35 _x40
  have h5 : ¬ p true 0 5 := fun t => c403 h t h2 _x30 _x41 _x36 _x35
  have h6 : ¬ p true 0 2 := fun t => c425 h t h2 _x32 _x41 _x40 _x35
  exact c988 h h6 h4 h5 h3 _x29 _x37 _x38 h1
theorem c3370 (_x29 : ¬ p true 1 3) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c3354 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : ¬ p true 3 5 := fun t => c3357 h t _x29 h0 h1 _x34 _x36 _x35 h3 _x6 _x5 _x4 _x3 _x1
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c586 h _x6 _x4 t h4 h6 h0
  have h8 : ¬ p false 4 6 := fun t => c508 h _x4 _x1 h4 h6 h0 t
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : ¬ p true 3 4 := fun t => c3365 h t _x29 _x42 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 h4 h12 t h0
  have h14 : ¬ p false 1 5 := fun t => c594 h _x6 _x4 h12 h4 t h0
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  exact c3369 h h16 h15 _x35 h11 h10 h9 h5 _x29 h1 _x34 _x36
theorem c3371 (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x8 : ¬ p false 1 3) (_x17 : ¬ p false 3 5) (_x9 : p false 1 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 4 := fun t => c562 h _x6 _x3 t _x9 _x10 _x21
  have h1 : ¬ p false 2 4 := fun t => c442 h _x6 _x2 t _x9 _x10 _x21
  exact c3319 h _x10 _x8 h0 _x17 _x14 h1 _x9 _x21 _x7 _x4 _x3 _x2
theorem c3372 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3337 h _x23 t _x22 _x37 _x31 _x40 _x41 _x30 _x29 _x36 _x35)
  have h1 : ¬ p true 0 6 := fun t => c377 h t h0 _x35 _x33 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c361 h h0 t _x33 _x36 _x32 _x31
  exact c1053 h _x22 _x23 h2 h1 _x30 _x37 _x40 _x41
theorem c3373 (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3372 h t _x22 _x33 _x37 _x31 _x30 _x40 _x41 _x29 _x32 _x36 _x35)
  have h1 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h2 : ¬ p true 0 5 := fun t => c329 h t h0 _x33 _x39 _x32 _x31
  have h3 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  exact c1043 h _x22 h3 h2 h1 _x30 _x37 _x40 _x41
theorem c3374 (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x38 : p true 3 5) (_x29 : p true 1 3) (_x32 : p true 1 6) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3373 h t _x33 _x37 _x31 _x39 _x30 _x40 _x41 _x38 _x29 _x32 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c301 h t h0 _x32 _x36 _x35 _x38
  have h2 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  have h3 : ¬ p true 0 5 := fun t => c283 h t h0 _x29 _x39 _x36 _x35
  have h4 : ¬ p true 0 2 := fun t => c305 h t h0 _x32 _x39 _x38 _x35
  exact c1038 h h4 h1 h3 h2 _x30 _x37 _x40 _x41
theorem c3375 (_x30 : ¬ p true 1 4) (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c3370 h t _x42 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c3354 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p true 4 5 := fun t => c815 h h1 h0 _x38 t _x34 _x36
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p true 4 6 := fun t => c811 h h1 h0 _x38 _x35 _x34 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p false 3 5 := fun t => c524 h _x3 _x1 h8 h5 h6 t
  have h10 : ¬ p false 1 3 := fun t => c550 h _x6 _x3 t h8 h3 h6
  have h11 : ¬ p false 2 5 := fun t => c404 h _x2 _x1 h8 h5 h6 t
  have h12 : ¬ p false 3 6 := fun t => c520 h _x3 _x1 h8 h3 h6 t
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h12 t)
  have h14 : ¬ p false 1 5 := fun t => c3371 h t h11 h10 h9 h8 h6 h7 _x6 _x4 _x3 _x2
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c853 h h1 h15 _x35 _x34 t h13
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c624 h _x5 _x2 t h17 h5 h6
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  exact c3374 h h19 h16 _x35 h15 h13 _x30 h2 h4 _x38 h0 h1 _x36
theorem c3376 (_x38 : p true 3 5) (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 3 := Classical.byContradiction (fun t => c3370 h t _x42 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c3354 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 4 6 := fun t => c811 h h2 h0 _x38 _x35 _x34 t
  have h4 : ¬ p true 4 5 := fun t => c815 h h2 h0 _x38 t _x34 _x36
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c3375 h t _x38 _x42 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h8 : ¬ p true 3 4 := fun t => c839 h h2 h7 t _x38 _x35 _x36
  have h9 : ¬ p true 3 6 := fun t => c831 h h2 h7 _x34 _x35 _x38 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h12 : ¬ p false 1 3 := fun t => c502 h _x6 _x1 t h10 h6 h1
  have h13 : ¬ p false 1 6 := fun t => c548 h _x3 _x1 t h1 h6 h10
  have h14 : ¬ p false 1 5 := fun t => c536 h _x3 _x1 t h1 h5 h10
  have h15 : ¬ p false 2 4 := fun t => c636 h _x5 _x2 t h10 h11 h1
  have h16 : ¬ p false 2 5 := fun t => c656 h _x3 _x2 t h1 h5 h10
  have h17 : ¬ p false 2 3 := fun t => c624 h _x5 _x2 t h10 h5 h1
  have h18 : ¬ p false 2 6 := fun t => c668 h _x3 _x2 t h1 h6 h10
  have h19 : ¬ p false 1 4 := fun t => c520 h _x3 _x1 t h6 h1 h11
  exact c1162 h h12 h19 h14 h13 h17 h15 h16 h18
theorem c3377 (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1098 h _x22 _x23 t _x27 _x31 _x38 _x40 _x42)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1103 h _x22 _x23 t _x27 _x31 _x38 _x40 _x42)
  exact c233 h h0 h1 _x29 _x32 _x36 _x34
theorem c3378 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3377 h t _x23 _x22 _x31 _x40 _x38 _x29 _x42 _x32 _x34 _x36)
  have h1 : ¬ p true 0 4 := fun t => c259 h h0 t _x37 _x29 _x28 _x36
  have h2 : ¬ p true 0 3 := fun t => c245 h h0 t _x37 _x34 _x28 _x32
  exact c1108 h _x22 _x23 h2 h1 _x31 _x38 _x40 _x42
theorem c3379 (_x22 : ¬ p true 0 1) (_x31 : ¬ p true 1 5) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3378 h t _x22 _x31 _x40 _x37 _x38 _x29 _x42 _x32 _x34 _x36 _x28)
  have h1 : ¬ p true 0 3 := fun t => c217 h t h0 _x34 _x41 _x32 _x29
  have h2 : ¬ p true 0 4 := fun t => c219 h t h0 _x36 _x32 _x29 _x37
  have h3 : ¬ p true 0 6 := fun t => c215 h t h0 _x34 _x37 _x29 _x32
  exact c1093 h _x22 h1 h2 h3 _x31 _x38 _x40 _x42
theorem c3380 (_x9 : p false 1 4) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p false 4 6 := fun t => c524 h _x3 _x1 _x9 t h1 h0
  have h3 : ¬ p false 3 4 := fun t => c514 h _x6 _x1 _x9 t h0 h1
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h2 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h6 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 h5 t _x35 _x36
  have h7 : ¬ p true 1 5 := fun t => c809 h t _x29 h5 h4 _x36 _x35
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h9 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 h8 h0 t
  have h10 : ¬ p false 3 6 := fun t => c520 h _x3 _x1 _x9 h8 h1 t
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c3379 h t h7 h6 h5 h4 _x38 _x29 _x42 _x32 _x34 _x36 _x28)
  have h14 : ¬ p true 0 3 := fun t => c187 h t h13 _x32 h4 _x34 h11
  have h15 : ¬ p true 0 4 := fun t => c179 h t h13 _x32 _x36 h11 h5
  have h16 : ¬ p true 0 6 := fun t => c159 h t h13 _x29 h5 _x34 _x36
  have h17 : ¬ p true 0 2 := fun t => c165 h t h13 _x29 h12 h4 _x34
  exact c1088 h h17 h14 h15 h16 h7 _x38 h6 _x42
theorem c3381 (_x41 : p true 4 6) (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t _x35 _x36
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 1 5 := fun t => c809 h t _x29 _x37 _x41 _x36 _x35
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c3379 h t h2 h0 _x37 _x41 _x38 _x29 _x42 _x32 _x34 _x36 _x28)
  have h5 : ¬ p true 0 3 := fun t => c181 h t h4 _x32 _x36 _x34 _x37
  have h6 : ¬ p true 0 6 := fun t => c159 h t h4 _x29 _x37 _x34 _x36
  have h7 : ¬ p true 0 2 := fun t => c161 h t h4 _x29 _x37 _x41 _x36
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c1088 h h7 h5 t h6 h2 _x38 h0 _x42)
  have h9 : ¬ p true 2 3 := fun t => c179 h h8 h4 _x32 _x36 t _x37
  have h10 : ¬ p true 3 6 := fun t => c163 h h8 h4 _x29 t _x36 _x34
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  exact c296 h _x2 _x1 h3 h1 h12 h11
theorem c3382 (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x20 : p false 4 6) (_x40 : ¬ p true 4 5) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x3 : p false 0 3) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p false 3 6 := fun t => c532 h _x3 _x1 h1 h0 _x20 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c3360 h t _x33 _x40 _x31 h3 _x37 _x30 _x38 _x42 _x32 _x34 _x36 _x28)
  have h5 : ¬ p true 0 3 := fun t => c181 h t h4 _x32 _x36 _x34 _x37
  have h6 : ¬ p true 0 6 := fun t => c159 h t h4 _x29 _x37 _x34 _x36
  have h7 : ¬ p true 0 2 := fun t => c173 h t h4 _x30 _x37 h3 _x36
  have h8 : ¬ p true 0 4 := fun t => c179 h t h4 _x32 _x36 _x33 _x37
  exact c1088 h h7 h5 h8 h6 _x31 _x38 _x40 _x42
theorem c3383 (_x37 : p true 3 4) (_x9 : ¬ p false 1 4) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t _x35 _x36
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c3381 h t _x37 _x38 _x29 _x42 _x32 _x34 _x36 _x35 _x28 _x2 _x1
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c508 h _x4 _x1 t h1 h2 h6
  have h8 : ¬ p false 2 4 := fun t => c644 h _x3 _x2 t h6 h2 h1
  have h9 : ¬ p false 2 3 := fun t => c628 h _x4 _x2 t h1 h2 h6
  have h10 : ¬ p false 1 6 := fun t => c544 h _x3 _x1 t h6 h4 h1
  have h11 : ¬ p false 2 6 := fun t => c664 h _x3 _x2 t h6 h4 h1
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c3382 h t h12 h6 h3 _x37 h0 _x38 _x29 _x42 _x32 _x34 _x36 _x28 _x3 _x1)
  have h14 : ¬ p true 3 6 := fun t => c853 h _x32 h13 _x35 _x34 _x37 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c532 h _x3 _x1 t h4 h6 h15
  have h17 : ¬ p false 2 5 := fun t => c648 h _x4 _x2 t h1 h15 h6
  exact c1162 h h7 _x9 h16 h10 h9 h8 h17 h11
theorem c3384 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3351 h t _x22 _x33 _x39 _x31 _x30 _x37 _x41 _x38 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c451 h t h0 _x35 _x31 _x30 _x41
  have h2 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h3 : ¬ p true 0 4 := fun t => c453 h t h0 _x35 _x31 _x32 _x41
  exact c992 h _x22 h3 h2 h1 _x33 _x37 _x38 _x39
theorem c3385 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x21 : p false 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 _x40 _x41 t
  have h2 : ¬ p true 2 3 := fun t => c795 h _x32 _x29 t _x35 _x40 _x41
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h4 : ¬ p false 1 5 := fun t => c534 h _x4 _x1 t _x21 h3 h0
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c3384 h t h5 h2 h1 _x40 _x41 _x37 _x30 _x38 _x32 _x36 _x35 _x28)
  have h7 : ¬ p true 0 4 := fun t => c421 h t h6 _x32 _x36 _x35 _x40
  have h8 : ¬ p true 0 2 := fun t => c425 h t h6 _x32 _x41 _x40 _x35
  exact c3073 h h7 h8 _x37 h2 h1 h5 _x38 _x32 _x36 _x40 _x34 _x41 _x35 _x30
theorem c3386 (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3359 h t _x22 _x33 _x40 _x31 _x39 _x30 _x38 _x42 _x32 _x34 _x36 _x28)
  have h1 : ¬ p true 0 6 := fun t => c203 h t h0 _x33 _x29 _x30 _x41
  have h2 : ¬ p true 0 4 := fun t => c209 h t h0 _x33 _x39 _x32 _x30
  exact c3110 h h1 _x22 h2 _x32 _x42 _x38 _x31 _x34 _x40 _x41 _x29
theorem c3387 (_x39 : p true 3 6) (_x31 : ¬ p true 1 5) (_x28 : p true 1 2) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3386 h t _x39 _x31 _x33 _x40 _x41 _x30 _x38 _x29 _x42 _x32 _x34 _x36 _x28)
  have h1 : ¬ p true 0 6 := fun t => c155 h t h0 _x29 _x33 _x34 _x41
  have h2 : ¬ p true 0 3 := fun t => c149 h t h0 _x28 _x34 _x41 _x39
  have h3 : ¬ p true 0 4 := fun t => c183 h t h0 _x32 _x39 _x33 _x34
  have h4 : ¬ p true 0 2 := fun t => c177 h t h0 _x30 _x41 _x39 _x33
  exact c1088 h h4 h2 h3 h1 _x31 _x38 _x40 _x42
theorem c3388 (_x31 : ¬ p true 1 5) (_x33 : p true 2 3) (_x40 : ¬ p true 4 5) (_x41 : p true 4 6) (_x16 : p false 3 4) (_x30 : p true 1 4) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c10 h t _x31)
  have h2 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 h1 h0 _x16 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  exact c3387 h h3 _x31 _x28 _x33 _x40 _x41 _x30 _x38 _x29 _x42 _x32 _x34 _x36
theorem c3389 (_x41 : p true 4 6) (_x37 : ¬ p true 3 4) (_x9 : ¬ p false 1 4) (_x38 : ¬ p true 3 5) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : ¬ p false 2 4 := fun t => c634 h _x6 _x2 t h2 h1 h0
  have h4 : ¬ p false 2 6 := fun t => c666 h _x4 _x2 t h0 h1 h2
  have h5 : ¬ p false 1 6 := fun t => c546 h _x4 _x1 t h0 h1 h2
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h7 : ¬ p true 4 5 := fun t => c3385 h t _x41 _x37 h6 _x38 _x29 h0 _x32 _x34 _x36 _x35 _x28 _x4 _x1
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 1 3 := fun t => c502 h _x6 _x1 t h2 h8 h0
  have h10 : ¬ p false 2 3 := fun t => c622 h _x6 _x2 t h2 h8 h0
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c3388 h t h11 h7 _x41 h2 h6 _x38 _x29 _x42 _x32 _x34 _x36 _x28 _x6 _x1)
  have h13 : ¬ p true 3 6 := fun t => c823 h h12 _x29 t _x41 _x34 _x35
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c654 h _x4 _x2 t h0 h14 h2
  have h16 : ¬ p false 1 5 := fun t => c534 h _x4 _x1 t h0 h14 h2
  exact c1162 h h9 _x9 h16 h5 h10 h3 h15 h4
theorem c3390 (_x42 : ¬ p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c3354 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h h1 t)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c3370 h t _x42 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h5 : ¬ p true 3 5 := fun t => c3376 h t _x42 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 1 4 := fun t => c3380 h t h5 h4 _x42 h0 _x34 _x36 _x35 h2 _x6 _x3 _x2 _x1
  have h8 : ¬ p true 3 4 := fun t => c3383 h t h7 h5 h4 _x42 h0 _x34 _x36 _x35 h2 _x4 _x3 _x2 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c546 h _x4 _x1 t h3 h6 h9
  have h11 : ¬ p false 2 6 := fun t => c666 h _x4 _x2 t h3 h6 h9
  have h12 : ¬ p false 2 4 := fun t => c634 h _x6 _x2 t h9 h6 h3
  have h13 : ¬ p true 4 6 := fun t => c3389 h t h8 h7 h5 h4 _x42 h0 _x34 _x36 _x35 h2 _x6 _x4 _x2 _x1
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c508 h _x4 _x1 t h6 h3 h14
  have h16 : ¬ p false 2 3 := fun t => c628 h _x4 _x2 t h6 h3 h14
  have h17 : ¬ p false 1 5 := fun t => c536 h _x3 _x1 t h3 h14 h9
  have h18 : ¬ p false 2 5 := fun t => c656 h _x3 _x2 t h3 h14 h9
  exact c1162 h h15 h7 h17 h10 h16 h12 h18 h11
theorem c3391 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c747 h _x32 _x28 t _x38 _x40 _x41
  have h1 : ¬ p true 3 6 := fun t => c759 h _x32 _x28 _x34 _x40 _x38 t
  have h2 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 _x34 t _x38 _x42
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c3064 h t _x23 _x38 _x32 _x36 _x40 _x34 _x41 _x35 _x30)
  have h4 : ¬ p true 0 5 := fun t => c473 h t h3 _x30 _x32 _x36 _x35
  have h5 : ¬ p true 0 6 := fun t => c467 h t h3 _x30 _x28 _x35 _x42
  exact c1000 h _x22 _x23 h4 h5 _x29 h0 h2 h1
theorem c3392 (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 3 := fun t => c747 h _x32 _x28 t _x38 _x40 _x41
  have h1 : ¬ p true 3 6 := fun t => c759 h _x32 _x28 _x34 _x40 _x38 t
  have h2 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 _x34 t _x38 _x42
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c3391 h t _x22 _x30 _x40 _x41 _x29 _x38 _x42 _x32 _x34 _x36 _x35 _x28)
  have h4 : ¬ p true 0 5 := fun t => c459 h t h3 _x36 _x32 _x30 _x40
  have h5 : ¬ p true 0 4 := fun t => c457 h t h3 _x35 _x42 _x32 _x30
  have h6 : ¬ p true 0 6 := fun t => c455 h t h3 _x35 _x40 _x30 _x32
  exact c995 h _x22 h5 h4 h6 _x29 h0 h2 h1
theorem c3393 (_x30 : p true 1 4) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3392 h t _x30 _x40 _x41 _x29 _x38 _x42 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 4 := fun t => c421 h t h0 _x32 _x36 _x35 _x40
  exact c3064 h h2 h1 _x38 _x32 _x36 _x40 _x34 _x41 _x35 _x30
theorem c3394 (_x25 : ¬ p true 0 4) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1005 h _x22 _x23 _x25 t _x29 _x33 _x37 _x39)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1010 h _x22 _x23 _x25 t _x29 _x33 _x37 _x39)
  exact c501 h h0 h1 _x40 _x34 _x28 _x32
theorem c3395 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3394 h t _x23 _x22 _x33 _x39 _x40 _x29 _x37 _x32 _x34 _x28)
  have h1 : ¬ p true 0 6 := fun t => c479 h t h0 _x34 _x35 _x31 _x32
  have h2 : ¬ p true 0 5 := fun t => c481 h t h0 _x34 _x36 _x32 _x31
  exact c1000 h _x22 _x23 h2 h1 _x29 _x33 _x37 _x39
theorem c3396 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3395 h t _x22 _x31 _x33 _x39 _x40 _x29 _x37 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c453 h t h0 _x35 _x31 _x32 _x41
  have h2 : ¬ p true 0 5 := fun t => c439 h t h0 _x28 _x32 _x41 _x40
  have h3 : ¬ p true 0 6 := fun t => c447 h t h0 _x34 _x40 _x31 _x32
  exact c995 h _x22 h1 h2 h3 _x29 _x33 _x37 _x39
theorem c3397 (_x40 : p true 4 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p true 3 4 := fun t => c755 h _x32 _x28 _x34 t _x38 _x42
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 3 6 := fun t => c759 h _x32 _x28 _x34 _x40 _x38 t
  have h3 : ¬ p true 2 3 := fun t => c747 h _x32 _x28 t _x38 _x40 _x41
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h5 : ¬ p true 1 4 := fun t => c3393 h t _x40 _x28 _x41 _x29 _x38 _x42 _x32 _x34 _x36 _x35
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c612 h _x6 _x5 t h6 h1 h4
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c3396 h t h8 h3 h2 _x40 _x41 _x29 h0 _x32 _x34 _x36 _x35 _x28)
  have h10 : ¬ p true 0 6 := fun t => c411 h t h9 h8 _x40 _x34 _x36
  have h11 : ¬ p true 0 4 := fun t => c415 h t h9 h8 _x42 _x36 _x34
  have h12 : ¬ p true 0 5 := fun t => c419 h t h9 _x32 _x36 _x34 _x40
  have h13 : ¬ p true 0 2 := fun t => c425 h t h9 _x32 _x41 _x40 _x35
  exact c990 h h13 h11 h12 h10 _x29 h3 h0 h2
theorem c3398 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x19 : p false 4 5) (_x41 : p true 4 6) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x38 : p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 _x19 _x16 _x8 t
  have h1 : ¬ p false 2 3 := fun t => c82 h _x5 _x2 t _x8 _x9 _x19
  have h2 : ¬ p false 3 6 := fun t => c618 h _x6 _x5 _x19 _x9 _x8 t
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h4 : ¬ p true 1 5 := fun t => c855 h _x32 t _x38 h3 _x34 _x41
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c610 h _x6 _x5 h5 _x8 _x16 t
  have h7 : ¬ p false 2 4 := fun t => c94 h _x5 _x2 t _x16 _x8 h5
  exact c1562 h _x7 h1 h7 _x14 h0 h2 h6 _x21
theorem c3399 (_x41 : p true 4 6) (_x21 : ¬ p false 5 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 3 4 := fun t => c755 h _x32 h1 _x34 t _x38 _x42
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : ¬ p true 4 5 := fun t => c3397 h t _x41 _x29 _x38 _x42 _x32 _x34 _x36 _x35 h1 _x6 _x5
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 h0 h3 h5 t
  have h7 : ¬ p false 1 4 := fun t => c3398 h t h6 h5 _x41 _x21 h0 h3 _x38 _x32 _x34 _x7 _x6 _x5 _x2
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 2 3 := fun t => c827 h _x32 h8 _x34 t _x38 _x42
  have h10 : ¬ p true 3 6 := fun t => c831 h _x32 h8 _x34 _x35 _x38 t
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : ¬ p false 1 5 := fun t => c84 h _x4 _x2 h11 h0 t h5
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c3355 h t h8 h9 h10 h13 h2 _x41 _x29 _x32 _x34 _x36 _x35)
  have h15 : ¬ p true 0 6 := fun t => c407 h t h14 h13 _x35 _x34 _x41
  have h16 : ¬ p true 0 4 := fun t => c415 h t h14 h13 _x42 _x36 _x34
  have h17 : ¬ p true 0 5 := fun t => c403 h t h14 h8 _x41 _x36 _x35
  have h18 : ¬ p true 0 2 := fun t => c417 h t h14 h13 _x42 _x41 _x34
  exact c990 h h18 h16 h17 h15 _x29 h9 h2 h10
theorem c3400 (_x9 : p false 1 4) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x15 : ¬ p false 2 6) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 2 3 := fun t => c202 h _x6 _x2 t _x8 _x9 _x20
  have h1 : ¬ p false 3 5 := fun t => c614 h _x6 _x5 t _x8 _x9 _x20
  exact c1512 h _x7 h0 _x13 _x15 _x10 h1 _x19 _x21
theorem c3401 (_x22 : ¬ p true 0 1) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3395 h t _x22 _x31 _x33 _x39 _x40 _x29 _x37 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h3 : ¬ p true 0 6 := fun t => c447 h t h0 _x34 _x40 _x31 _x32
  exact c995 h _x22 h2 h1 h3 _x29 _x33 _x37 _x39
theorem c3402 (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x31 : p true 1 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3401 h t _x33 _x30 _x39 _x40 _x31 _x29 _x37 _x42 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 6 := fun t => c411 h t h0 _x31 _x40 _x34 _x36
  have h3 : ¬ p true 0 4 := fun t => c415 h t h0 _x31 _x42 _x36 _x34
  have h4 : ¬ p true 0 5 := fun t => c419 h t h0 _x32 _x36 _x34 _x40
  exact c990 h h1 h3 h4 h2 _x29 _x33 _x37 _x39
theorem c3403 (_x40 : p true 4 5) (_x20 : p false 4 6) (_x21 : ¬ p false 5 6) (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 3 4 := fun t => c755 h _x32 h0 _x34 t _x38 _x42
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 5 := fun t => c610 h _x6 _x5 t h3 h2 _x20
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : ¬ p false 2 6 := fun t => c160 h _x2 _x1 h3 h2 _x20 t
  have h7 : ¬ p true 3 6 := fun t => c759 h _x32 h0 _x34 _x40 _x38 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c510 h _x5 _x1 h3 h8 _x20 t
  have h10 : ¬ p false 2 4 := fun t => c164 h _x2 _x1 h3 h8 _x20 t
  have h11 : ¬ p false 1 4 := fun t => c3400 h t h10 h9 h6 h4 _x20 _x21 h3 _x7 _x6 _x5 _x2
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c827 h _x32 h12 _x34 t _x38 _x42
  exact c3402 h h13 h12 h0 h7 _x40 h5 _x29 h1 _x42 _x32 _x34 _x36 _x35
theorem c3404 (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c1048 h _x22 _x23 t _x27 _x30 _x37 _x40 _x41)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1053 h _x22 _x23 t _x27 _x30 _x37 _x40 _x41)
  exact c357 h h0 h1 _x33 _x28 _x32 _x42
theorem c3405 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3404 h t _x23 _x22 _x33 _x30 _x40 _x41 _x37 _x42 _x32 _x28)
  have h1 : ¬ p true 0 3 := fun t => c359 h h0 t _x33 _x35 _x31 _x32
  have h2 : ¬ p true 0 5 := fun t => c381 h h0 t _x38 _x33 _x28 _x32
  exact c1058 h _x22 _x23 h1 h2 _x30 _x37 _x40 _x41
theorem c3406 (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3405 h t _x22 _x33 _x30 _x40 _x31 _x41 _x37 _x38 _x42 _x32 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c329 h t h0 _x33 _x39 _x32 _x31
  have h2 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  have h3 : ¬ p true 0 6 := fun t => c327 h t h0 _x33 _x38 _x31 _x32
  exact c1043 h _x22 h2 h1 h3 _x30 _x37 _x40 _x41
theorem c3407 (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3406 h t _x33 _x30 _x39 _x40 _x31 _x41 _x37 _x38 _x42 _x32 _x36 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 _x42 _x35 _x33
  have h2 : ¬ p true 0 2 := fun t => c309 h t h0 _x32 _x42 _x38 _x33
  have h3 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  have h4 : ¬ p true 0 5 := fun t => c299 h t h0 _x32 _x36 _x33 _x38
  exact c1038 h h2 h1 h4 h3 _x30 _x37 _x40 _x41
theorem c3408 (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c3354 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c3390 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 3 4 := fun t => c755 h h2 h1 _x34 t _x38 h3
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : ¬ p false 5 6 := fun t => c3357 h _x38 _x29 t h2 _x34 _x36 _x35 h1 _x6 _x5 _x4 _x3 _x1
  have h8 : ¬ p true 4 6 := fun t => c3399 h t h7 _x29 _x38 h3 h2 _x34 _x36 _x35 h0 _x6 _x5 _x4 _x2 _x1
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c610 h _x6 _x5 t h6 h5 h9
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c3403 h t h9 h7 _x29 _x38 h3 h2 _x34 _x36 _x35 h0 _x6 _x5 _x2 _x1
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c510 h _x5 _x1 h6 t h9 h13
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c833 h h11 t _x34 _x36 h15 _x38
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p false 2 3 := fun t => c82 h _x5 _x2 t h6 h17 h13
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  exact c3407 h h19 h16 h1 h15 h12 h11 h8 h4 _x38 h3 h2 _x36 _x35
theorem c3409 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3404 h t _x23 _x22 _x33 _x30 _x40 _x41 _x37 _x42 _x32 _x28)
  have h1 : ¬ p true 0 5 := fun t => c375 h h0 t _x35 _x28 _x29 _x39
  have h2 : ¬ p true 0 3 := fun t => c365 h h0 t _x38 _x35 _x28 _x32
  exact c1058 h _x22 _x23 h2 h1 _x30 _x37 _x40 _x41
theorem c3410 (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3409 h t _x22 _x33 _x39 _x30 _x40 _x41 _x29 _x37 _x38 _x42 _x32 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c325 h t h0 _x33 _x29 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h3 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  exact c1043 h _x22 h3 h1 h2 _x30 _x37 _x40 _x41
theorem c3411 (_x33 : p true 2 3) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3410 h t _x33 _x28 _x39 _x30 _x40 _x41 _x29 _x37 _x38 _x42 _x32 _x35)
  have h1 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 _x39 _x42 _x35
  have h2 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 _x42 _x35 _x33
  have h3 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h4 : ¬ p true 0 6 := fun t => c275 h t h0 _x29 _x33 _x35 _x42
  exact c1038 h h1 h2 h3 h4 _x30 _x37 _x40 _x41
theorem c3412 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3337 h _x23 t _x22 _x37 _x31 _x40 _x41 _x30 _x29 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  have h2 : ¬ p true 0 6 := fun t => c375 h t h0 _x35 _x28 _x29 _x39
  exact c1053 h _x22 _x23 h1 h2 _x30 _x37 _x40 _x41
theorem c3413 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3412 h t _x22 _x31 _x39 _x30 _x40 _x41 _x29 _x37 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c337 h t h0 _x35 _x42 _x32 _x29
  have h3 : ¬ p true 0 5 := fun t => c339 h t h0 _x36 _x32 _x29 _x38
  exact c1043 h _x22 h2 h3 h1 _x30 _x37 _x40 _x41
theorem c3414 (_x31 : p true 1 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3413 h t _x31 _x39 _x30 _x40 _x41 _x29 _x37 _x38 _x42 _x32 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 _x39 _x42 _x35
  have h2 : ¬ p true 0 3 := fun t => c301 h t h0 _x32 _x36 _x35 _x38
  have h3 : ¬ p true 0 6 := fun t => c279 h t h0 _x29 _x38 _x35 _x36
  have h4 : ¬ p true 0 5 := fun t => c283 h t h0 _x29 _x39 _x36 _x35
  exact c1038 h h1 h2 h4 h3 _x30 _x37 _x40 _x41
theorem c3415 (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : ¬ p true 2 3 := fun t => c3411 h t _x39 _x30 _x40 _x41 _x29 _x37 _x38 _x42 _x32 _x36 _x35 _x28
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p false 1 5 := fun t => c68 h _x2 _x1 t h0 h1 h3
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  exact c3414 h h5 _x39 _x28 _x30 _x40 _x41 _x29 _x37 _x38 _x42 _x32 _x36 _x35
theorem c3416 (_x38 : p true 3 5) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c3390 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c3354 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p true 3 4 := fun t => c755 h h1 h3 _x34 t _x38 h0
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c3408 h t _x38 _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h7 : ¬ p true 4 6 := fun t => c811 h h1 h6 _x38 _x35 _x34 t
  have h8 : ¬ p true 4 5 := fun t => c815 h h1 h6 _x38 t _x34 _x36
  have h9 : ¬ p true 1 4 := fun t => c817 h t h6 _x38 h0 _x36 _x34
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h12 : ¬ p true 3 6 := fun t => c3415 h t h9 h8 h7 h6 h4 _x38 h0 h1 _x36 _x35 h3 _x2 _x1
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c530 h _x6 _x1 t h11 h5 h13
  have h15 : ¬ p false 2 3 := fun t => c630 h _x5 _x2 t h13 h10 h11
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : p true 0 1 := Classical.byContradiction (fun t => c3131 h t h9 h6 h0 h17 h4 h1 h16 h8 _x36 h7 _x35)
  have h19 : ¬ p true 0 3 := fun t => c307 h t h18 h1 h0 _x35 h17
  have h20 : ¬ p true 0 5 := fun t => c277 h t h18 h6 h17 _x36 h0
  have h21 : ¬ p true 0 2 := fun t => c281 h t h18 h6 _x38 h0 _x36
  have h22 : ¬ p true 0 6 := fun t => c275 h t h18 h6 h17 _x35 h0
  exact c1038 h h21 h19 h20 h22 h9 h4 h8 h7
theorem c3417 (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1004 h _x22 _x23 t _x27 _x29 _x33 _x38 _x39)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c999 h _x22 _x23 t _x27 _x29 _x33 _x38 _x39)
  exact c481 h h1 h0 _x34 _x36 _x32 _x31
theorem c3418 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3417 h t _x23 _x22 _x31 _x39 _x33 _x29 _x38 _x32 _x34 _x36)
  have h1 : ¬ p true 0 4 := fun t => c485 h h0 t _x40 _x35 _x28 _x32
  have h2 : ¬ p true 0 5 := fun t => c501 h h0 t _x40 _x34 _x28 _x32
  exact c1009 h _x22 _x23 h1 h2 _x29 _x33 _x38 _x39
theorem c3419 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3418 h t _x22 _x31 _x39 _x33 _x40 _x29 _x38 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c453 h t h0 _x35 _x31 _x32 _x41
  have h2 : ¬ p true 0 5 := fun t => c439 h t h0 _x28 _x32 _x41 _x40
  have h3 : ¬ p true 0 6 := fun t => c447 h t h0 _x34 _x40 _x31 _x32
  exact c994 h _x22 h1 h2 h3 _x29 _x33 _x38 _x39
theorem c3420 (_x31 : p true 1 5) (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3419 h t _x31 _x41 _x39 _x33 _x40 _x29 _x38 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c411 h t h0 _x31 _x40 _x34 _x36
  have h2 : ¬ p true 0 4 := fun t => c415 h t h0 _x31 _x42 _x36 _x34
  have h3 : ¬ p true 0 5 := fun t => c419 h t h0 _x32 _x36 _x34 _x40
  have h4 : ¬ p true 0 2 := fun t => c425 h t h0 _x32 _x41 _x40 _x35
  exact c989 h h4 h2 h3 h1 _x29 _x33 _x38 _x39
theorem c3421 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3059 h t _x23 _x39 _x29 _x33 _x32 _x38 _x36 _x40 _x34 _x41 _x35 _x30)
  have h1 : ¬ p true 0 5 := fun t => c473 h t h0 _x30 _x32 _x36 _x35
  have h2 : ¬ p true 0 6 := fun t => c467 h t h0 _x30 _x28 _x35 _x42
  exact c999 h _x22 _x23 h1 h2 _x29 _x33 _x38 _x39
theorem c3422 (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3421 h t _x22 _x30 _x41 _x39 _x33 _x40 _x29 _x38 _x42 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h3 : ¬ p true 0 6 := fun t => c455 h t h0 _x35 _x40 _x30 _x32
  exact c994 h _x22 h2 h1 h3 _x29 _x33 _x38 _x39
theorem c3423 (_x30 : p true 1 4) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3422 h t _x30 _x28 _x41 _x39 _x33 _x40 _x29 _x38 _x42 _x32 _x34 _x36 _x35)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 4 := fun t => c421 h t h0 _x32 _x36 _x35 _x40
  exact c3059 h h2 h1 _x39 _x29 _x33 _x32 _x38 _x36 _x40 _x34 _x41 _x35 _x30
theorem c3424 (_x41 : p true 4 6) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p true 1 5 := fun t => c3420 h t _x41 _x39 _x33 _x40 _x29 _x38 _x42 _x32 _x34 _x36 _x35 _x28
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c590 h _x6 _x4 t h3 h1 h0
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  exact c3423 h h5 _x41 _x28 _x35 _x39 _x33 _x40 _x29 _x38 _x42 _x32 _x34 _x36
theorem c3425 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3418 h t _x22 _x31 _x39 _x33 _x40 _x29 _x38 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h3 : ¬ p true 0 6 := fun t => c447 h t h0 _x34 _x40 _x31 _x32
  exact c994 h _x22 h2 h1 h3 _x29 _x33 _x38 _x39
theorem c3426 (_x31 : p true 1 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x40 : p true 4 5) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3425 h t _x31 _x30 _x39 _x33 _x40 _x29 _x38 _x42 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 6 := fun t => c411 h t h0 _x31 _x40 _x34 _x36
  have h3 : ¬ p true 0 4 := fun t => c415 h t h0 _x31 _x42 _x36 _x34
  have h4 : ¬ p true 0 5 := fun t => c419 h t h0 _x32 _x36 _x34 _x40
  exact c989 h h1 h3 h4 h2 _x29 _x33 _x38 _x39
theorem c3427 (_x40 : p true 4 5) (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p true 1 3 := fun t => c803 h _x32 t _x37 _x34 _x35 _x42
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p true 2 3 := fun t => c743 h _x32 _x28 t _x37 _x40 _x42
  have h4 : ¬ p true 3 6 := fun t => c771 h _x32 _x28 _x35 _x40 _x37 t
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c3424 h t h4 h3 _x40 h0 _x38 _x42 _x32 _x34 _x36 _x35 _x28 _x6 _x4
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c614 h _x6 _x5 h2 h1 t h7
  have h9 : ¬ p false 1 5 := fun t => c608 h _x5 _x4 h7 h5 h1 t
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  exact c3426 h h11 h10 _x28 h4 h3 _x40 h0 _x38 _x42 _x32 _x34 _x36 _x35
theorem c3428 (_x9 : p false 1 4) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x8 : p false 1 3) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 4 6 := fun t => c506 h _x6 _x1 _x8 _x17 _x19 t
  have h1 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 _x8 _x17 _x19 t
  have h2 : ¬ p false 5 6 := fun t => c586 h _x6 _x4 _x9 _x8 _x17 t
  have h3 : ¬ p false 2 5 := fun t => c102 h _x4 _x2 t _x17 _x8 _x9
  have h4 : ¬ p false 3 6 := fun t => c518 h _x6 _x1 _x9 _x19 _x17 t
  have h5 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 _x9 _x19 _x17 t
  exact c1562 h _x7 h5 h1 h3 _x11 h4 h0 h2
theorem c3429 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3417 h t _x23 _x22 _x31 _x39 _x33 _x29 _x38 _x32 _x34 _x36)
  have h1 : ¬ p true 0 4 := fun t => c471 h h0 t _x30 _x31 _x35 _x36
  have h2 : ¬ p true 0 5 := fun t => c495 h h0 t _x35 _x28 _x30 _x41
  exact c1009 h _x22 _x23 h1 h2 _x29 _x33 _x38 _x39
theorem c3430 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3429 h t _x22 _x31 _x39 _x33 _x30 _x41 _x29 _x38 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c451 h t h0 _x35 _x31 _x30 _x41
  have h2 : ¬ p true 0 5 := fun t => c463 h t h0 _x36 _x41 _x30 _x31
  have h3 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  exact c994 h _x22 h3 h2 h1 _x29 _x33 _x38 _x39
theorem c3431 (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x33 : ¬ p true 2 3) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3430 h t _x31 _x39 _x33 _x30 _x41 _x29 _x38 _x42 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c407 h t h0 _x31 _x35 _x34 _x41
  have h2 : ¬ p true 0 4 := fun t => c415 h t h0 _x31 _x42 _x36 _x34
  have h3 : ¬ p true 0 5 := fun t => c403 h t h0 _x30 _x41 _x36 _x35
  have h4 : ¬ p true 0 2 := fun t => c417 h t h0 _x31 _x42 _x41 _x34
  exact c989 h h4 h2 h3 h1 _x29 _x33 _x38 _x39
theorem c3432 (_x37 : p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 1 3 := fun t => c803 h _x32 t _x37 _x34 _x35 _x42
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c3309 h _x37 _x38 h2 t _x34 _x36 _x35 _x7 _x6 _x5 _x4 _x2
  have h5 : ¬ p true 4 5 := fun t => c3427 h t _x37 _x38 _x42 _x32 _x34 _x36 _x35 h1 _x6 _x5 _x4
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 4 6 := fun t => c506 h _x6 _x1 h3 h0 h6 t
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h9 : ¬ p false 1 4 := fun t => c3428 h t h6 h4 h3 h0 _x7 _x6 _x4 _x2 _x1
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c835 h _x32 h10 _x37 t _x35 _x42
  have h12 : ¬ p true 3 6 := fun t => c775 h h10 h1 _x35 _x42 t _x37
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p false 1 5 := fun t => c84 h _x4 _x2 h13 h3 t h6
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  exact c3431 h h15 h12 h1 h11 h10 h8 h2 _x38 _x42 _x32 _x34 _x36 _x35
theorem c3433 (_x40 : p true 4 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p true 1 5 := fun t => c859 h _x32 t _x40 _x34 _x33 _x39
  have h1 : ¬ p true 1 4 := fun t => c843 h _x32 t _x40 _x35 _x33 _x39
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h4 : ¬ p false 5 6 := fun t => c562 h _x6 _x3 _x16 h3 h2 t
  have h5 : ¬ p false 4 6 := fun t => c610 h _x6 _x5 h2 _x8 _x16 t
  have h6 : ¬ p false 2 5 := fun t => c100 h _x3 _x2 t h2 h3 _x16
  have h7 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t h3 h2 _x17
  have h8 : ¬ p false 1 6 := fun t => c598 h _x6 _x4 _x16 _x17 h2 t
  have h9 : ¬ p false 2 3 := fun t => c88 h _x4 _x2 t _x17 h2 h3
  have h10 : ¬ p false 3 6 := fun t => c612 h _x6 _x5 h2 h3 _x16 t
  exact c1562 h _x7 h9 h7 h6 h8 h10 h5 h4
theorem c3434 (_x33 : p true 2 3) (_x39 : p true 3 6) (_x8 : p false 1 3) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : ¬ p true 4 5 := fun t => c3433 h t _x33 _x39 _x8 _x16 _x17 _x32 _x34 _x35 h0 _x6 _x5 _x4 _x3 _x2
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 _x8 _x17 h2 t
  have h4 : ¬ p false 4 6 := fun t => c506 h _x6 _x1 _x8 _x17 h2 t
  have h5 : ¬ p false 5 6 := fun t => c502 h _x6 _x1 _x8 _x16 h2 t
  have h6 : ¬ p false 2 5 := fun t => c40 h _x2 _x1 _x8 _x16 h2 t
  have h7 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 h2 _x16 _x8 t
  have h8 : ¬ p false 1 4 := fun t => c3428 h t h2 h7 _x8 _x17 h0 _x6 _x4 _x2 _x1
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c829 h t h9 _x34 _x33 _x39 _x42
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h12 : ¬ p false 3 6 := fun t => c602 h _x6 _x4 h2 h11 _x8 t
  have h13 : ¬ p false 2 3 := fun t => c68 h _x2 _x1 h11 h2 _x16 t
  exact c1562 h h0 h13 h3 h6 h7 h12 h4 h5
theorem c3435 (_x27 : ¬ p true 0 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1006 h _x22 _x23 t _x27 _x29 _x33 _x37 _x38)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c1001 h _x22 _x23 t _x27 _x29 _x33 _x37 _x38)
  exact c481 h h1 h0 _x34 _x36 _x32 _x31
theorem c3436 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c3435 h t _x23 _x22 _x31 _x33 _x29 _x37 _x38 _x32 _x34 _x36)
  have h1 : ¬ p true 0 4 := fun t => c485 h h0 t _x40 _x35 _x28 _x32
  have h2 : ¬ p true 0 5 := fun t => c501 h h0 t _x40 _x34 _x28 _x32
  exact c1011 h _x22 _x23 h1 h2 _x29 _x33 _x37 _x38
theorem c3437 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3436 h t _x22 _x31 _x40 _x33 _x29 _x37 _x38 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c453 h t h0 _x35 _x31 _x32 _x41
  have h2 : ¬ p true 0 5 := fun t => c439 h t h0 _x28 _x32 _x41 _x40
  have h3 : ¬ p true 0 6 := fun t => c447 h t h0 _x34 _x40 _x31 _x32
  exact c996 h _x22 h1 h2 h3 _x29 _x33 _x37 _x38
theorem c3438 (_x9 : p false 1 4) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p false 4 6 := fun t => c614 h _x6 _x5 h2 h1 _x9 t
  have h4 : ¬ p false 1 5 := fun t => c88 h _x4 _x2 h0 h2 t _x9
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c3437 h t h6 h5 _x40 _x33 _x29 _x37 _x38 _x32 _x34 _x36 _x35 _x28)
  have h8 : ¬ p true 0 4 := fun t => c415 h t h7 h6 _x42 _x36 _x34
  have h9 : ¬ p true 0 5 := fun t => c419 h t h7 _x32 _x36 _x34 _x40
  have h10 : ¬ p true 0 2 := fun t => c425 h t h7 _x32 h5 _x40 _x35
  exact c3051 h h9 h8 h10 _x37 _x33 h6 _x38 _x34 _x29 _x36 _x40
theorem c3439 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1011 h _x22 _x23 t _x26 _x29 _x33 _x37 _x38)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1001 h _x22 _x23 _x26 t _x29 _x33 _x37 _x38)
  exact c467 h h1 h0 _x30 _x28 _x35 _x42
theorem c3440 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3439 h t _x23 _x22 _x30 _x33 _x29 _x37 _x38 _x42 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c473 h h0 t _x30 _x32 _x36 _x35
  have h2 : ¬ p true 0 6 := fun t => c497 h t h0 _x35 _x34 _x30 _x32
  exact c1006 h _x22 _x23 h1 h2 _x29 _x33 _x37 _x38
theorem c3441 (_x22 : ¬ p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3440 h t _x22 _x30 _x33 _x29 _x37 _x38 _x42 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h3 : ¬ p true 0 6 := fun t => c455 h t h0 _x35 _x40 _x30 _x32
  exact c996 h _x22 h2 h1 h3 _x29 _x33 _x37 _x38
theorem c3442 (_x30 : p true 1 4) (_x40 : p true 4 5) (_x28 : p true 1 2) (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3441 h t _x30 _x40 _x33 _x29 _x37 _x38 _x42 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 6 := fun t => c399 h t h0 _x30 _x40 _x35 _x36
  have h3 : ¬ p true 0 4 := fun t => c421 h t h0 _x32 _x36 _x35 _x40
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c991 h h1 h3 t h2 _x29 _x33 _x37 _x38)
  exact c419 h h4 h0 _x32 _x36 _x34 _x40
theorem c3443 (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x2 : p false 0 2) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) : False := by
  have h0 : ¬ p false 1 4 := fun t => c3438 h t _x40 _x33 _x29 _x37 _x38 _x42 _x32 _x34 _x36 _x35 _x28 _x6 _x5 _x4 _x2
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  exact c3442 h h1 _x40 _x28 _x33 _x29 _x37 _x38 _x42 _x32 _x34 _x36 _x35
theorem c3444 (_x31 : p true 1 5) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x33 : ¬ p true 2 3) (_x42 : p true 5 6) (_x37 : ¬ p true 3 4) (_x41 : p true 4 6) (_x38 : ¬ p true 3 5) (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3312 h t _x33 _x30 _x31 _x42 _x37 _x41 _x38 _x29 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c407 h t h0 _x31 _x35 _x34 _x41
  have h2 : ¬ p true 0 4 := fun t => c415 h t h0 _x31 _x42 _x36 _x34
  have h3 : ¬ p true 0 5 := fun t => c397 h t h0 _x30 _x34 _x36 _x42
  have h4 : ¬ p true 0 2 := fun t => c417 h t h0 _x31 _x42 _x41 _x34
  exact c991 h h4 h2 h3 h1 _x29 _x33 _x37 _x38
theorem c3445 (_x33 : ¬ p true 2 3) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p true 4 5 := fun t => c3443 h t _x33 _x2 _x29 _x37 _x38 _x42 _x32 _x34 _x36 _x35 _x28 _x6 _x5 _x4
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c506 h _x6 _x1 h0 h1 h4 t
  have h6 : ¬ p false 1 4 := fun t => c56 h _x2 _x1 t h4 h1 h2
  have h7 : ¬ p false 1 5 := fun t => c84 h _x4 _x2 h2 h0 t h4
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  exact c3444 h h10 h9 _x28 _x33 _x42 _x37 h8 _x38 _x29 _x34 _x36 _x35
theorem c3446 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1008 h _x22 _x23 t _x26 _x29 _x37 _x38 _x39)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c998 h _x22 _x23 _x26 t _x29 _x37 _x38 _x39)
  exact c479 h h1 h0 _x34 _x35 _x31 _x32
theorem c3447 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3446 h t _x23 _x22 _x31 _x39 _x29 _x37 _x38 _x32 _x34 _x35)
  have h1 : ¬ p true 0 4 := fun t => c481 h h0 t _x34 _x36 _x32 _x31
  have h2 : ¬ p true 0 6 := fun t => c501 h t h0 _x40 _x34 _x28 _x32
  exact c1003 h _x22 _x23 h1 h2 _x29 _x37 _x38 _x39
theorem c3448 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3447 h t _x22 _x31 _x40 _x39 _x29 _x37 _x38 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c453 h t h0 _x35 _x31 _x32 _x41
  have h2 : ¬ p true 0 5 := fun t => c439 h t h0 _x28 _x32 _x41 _x40
  have h3 : ¬ p true 0 6 := fun t => c447 h t h0 _x34 _x40 _x31 _x32
  exact c993 h _x22 h1 h2 h3 _x29 _x37 _x38 _x39
theorem c3449 (_x9 : p false 1 4) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : ¬ p false 4 6 := fun t => c614 h _x6 _x5 h3 h1 _x9 t
  have h5 : ¬ p false 1 5 := fun t => c612 h _x6 _x5 t _x9 h2 h0
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c3448 h t h7 h6 _x40 _x39 _x29 _x37 _x38 _x32 _x34 _x36 _x35 _x28)
  have h9 : ¬ p true 0 6 := fun t => c411 h t h8 h7 _x40 _x34 _x36
  have h10 : ¬ p true 0 4 := fun t => c415 h t h8 h7 _x42 _x36 _x34
  have h11 : ¬ p true 0 5 := fun t => c419 h t h8 _x32 _x36 _x34 _x40
  have h12 : ¬ p true 0 2 := fun t => c425 h t h8 _x32 h6 _x40 _x35
  exact c988 h h12 h10 h11 h9 _x29 _x37 _x38 _x39
theorem c3450 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c3449 h t _x40 _x39 _x29 _x37 _x38 _x42 _x32 _x34 _x36 _x35 _x28 _x6 _x5
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h4 : ¬ p true 1 5 := fun t => c3447 h _x23 _x22 t _x40 _x39 _x29 _x37 _x38 _x32 _x34 _x36 _x35 _x28
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h4)
  have h6 : ¬ p false 4 6 := fun t => c610 h _x6 _x5 h5 h2 h3 t
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c3069 h t _x23 _x29 _x37 _x39 _x38 _x32 _x36 _x40 _x34 h7 _x35 h1)
  have h9 : ¬ p true 0 5 := fun t => c473 h t h8 h1 _x32 _x36 _x35
  have h10 : ¬ p true 0 6 := fun t => c467 h t h8 h1 _x28 _x35 _x42
  exact c998 h _x22 _x23 h9 h10 _x29 _x37 _x38 _x39
theorem c3451 (_x22 : ¬ p true 0 1) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c3449 h t _x40 _x39 _x29 _x37 _x38 _x42 _x32 _x34 _x36 _x35 _x28 _x6 _x5
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c3450 h t _x22 _x40 _x39 _x29 _x37 _x38 _x42 _x32 _x34 _x36 _x35 _x28 _x6 _x5)
  have h3 : ¬ p true 0 5 := fun t => c459 h t h2 _x36 _x32 h1 _x40
  have h4 : ¬ p true 0 4 := fun t => c457 h t h2 _x35 _x42 _x32 h1
  have h5 : ¬ p true 0 6 := fun t => c455 h t h2 _x35 _x40 h1 _x32
  exact c993 h _x22 h4 h3 h5 _x29 _x37 _x38 _x39
theorem c3452 (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x5 : p false 0 5) (_x29 : ¬ p true 1 3) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c3449 h t _x40 _x39 _x29 _x37 _x38 _x42 _x32 _x34 _x36 _x35 _x28 _x6 _x5
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c3451 h t _x40 _x39 _x29 _x37 _x38 _x42 _x32 _x34 _x36 _x35 _x28 _x6 _x5)
  have h3 : ¬ p true 0 2 := fun t => c401 h t h2 h1 _x40 _x42 _x36
  have h4 : ¬ p true 0 6 := fun t => c399 h t h2 h1 _x40 _x35 _x36
  have h5 : ¬ p true 0 4 := fun t => c421 h t h2 _x32 _x36 _x35 _x40
  have h6 : ¬ p true 0 5 := fun t => c419 h t h2 _x32 _x36 _x34 _x40
  exact c988 h h3 h5 h6 h4 _x29 _x37 _x38 _x39
theorem c3453 (_x29 : ¬ p true 1 3) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c3354 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c3390 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h3 : ¬ p true 3 5 := fun t => c3416 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h4 : ¬ p true 3 4 := fun t => c3432 h t h3 h2 h1 _x34 _x36 _x35 h0 _x6 _x5 _x4 _x2 _x1
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c3445 h t _x29 h4 h3 h2 h1 _x34 _x36 _x35 h7 _x6 _x5 _x4 _x2 _x1)
  have h10 : ¬ p true 3 6 := fun t => c3434 h h9 t h8 h5 h6 h2 h1 _x34 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p true 4 5 := fun t => c3452 h t h10 _x5 _x29 h4 h3 h2 h1 _x34 _x36 _x35 h7 _x6
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c506 h _x6 _x1 h8 h6 h13 t
  have h15 : ¬ p false 1 4 := fun t => c518 h _x6 _x1 t h13 h6 h11
  have h16 : ¬ p false 1 5 := fun t => c602 h _x6 _x4 h13 t h8 h11
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : p true 0 1 := Classical.byContradiction (fun t => c3368 h t h10 h19 h4 h17 h18 h3 _x29 h1 _x34 _x36 _x35)
  have h21 : ¬ p true 0 6 := fun t => c407 h t h20 h19 _x35 _x34 h17
  have h22 : ¬ p true 0 4 := fun t => c415 h t h20 h19 h2 _x36 _x34
  have h23 : ¬ p true 0 5 := fun t => c397 h t h20 h18 _x34 _x36 h2
  have h24 : ¬ p true 0 2 := fun t => c417 h t h20 h19 h2 h17 _x34
  exact c988 h h24 h22 h23 h21 _x29 h4 h3 h10
theorem c3454 (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x12 : ¬ p false 2 3) (_x21 : ¬ p false 5 6) (_x14 : ¬ p false 2 5) (_x11 : ¬ p false 1 6) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c570 h _x6 _x3 _x17 _x10 _x9 t
  have h1 : ¬ p false 2 4 := fun t => c92 h _x3 _x2 t _x9 _x10 _x17
  exact c1562 h _x7 _x12 h1 _x14 _x11 _x18 h0 _x21
theorem c3455 (_x39 : p true 3 6) (_x29 : p true 1 3) (_x37 : ¬ p true 3 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 1 4 := fun t => c825 h t _x29 _x39 _x42 _x35 _x34
  have h3 : ¬ p true 4 5 := fun t => c761 h _x29 h1 _x34 t _x42 _x39
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h6 : ¬ p false 1 6 := fun t => c616 h _x6 _x5 _x17 h0 h4 t
  have h7 : ¬ p false 2 5 := fun t => c52 h _x2 _x1 h4 h0 _x17 t
  have h8 : ¬ p false 5 6 := fun t => c514 h _x6 _x1 h4 h0 _x17 t
  have h9 : ¬ p false 2 3 := fun t => c56 h _x2 _x1 h4 h5 _x17 t
  have h10 : ¬ p false 3 6 := fun t => c518 h _x6 _x1 h4 h5 _x17 t
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h9 t)
  have h12 : ¬ p false 1 5 := fun t => c3454 h t h10 h9 h8 h7 h6 h4 _x17 _x7 _x6 _x3 _x2
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c823 h h13 _x29 _x39 t _x34 _x35
  exact c3340 h h11 _x37 h1 h13 _x39 h3 h14 h2 _x42 _x29 _x36 _x35
theorem c3456 (_x33 : p true 2 3) (_x18 : p false 3 6) (_x29 : p true 1 3) (_x16 : p false 3 4) (_x17 : p false 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 4 5 := fun t => c791 h _x32 _x29 _x33 _x34 t _x42
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h2 : ¬ p false 1 4 := fun t => c518 h _x6 _x1 t h1 _x17 _x18
  have h3 : ¬ p false 1 6 := fun t => c538 h _x5 _x1 t _x18 _x16 h1
  have h4 : ¬ p false 2 6 := fun t => c658 h _x5 _x2 t _x18 _x16 h1
  have h5 : ¬ p false 2 5 := fun t => c650 h _x6 _x2 t h1 _x16 _x18
  have h6 : ¬ p false 1 5 := fun t => c530 h _x6 _x1 t h1 _x16 _x18
  have h7 : ¬ p false 2 4 := fun t => c638 h _x6 _x2 t h1 _x17 _x18
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h9 : ¬ p true 4 6 := fun t => c797 h h8 _x29 _x33 _x35 _x42 t
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c506 h _x6 _x1 t _x17 h1 h10
  have h12 : ¬ p false 2 3 := fun t => c626 h _x6 _x2 t _x17 h1 h10
  exact c1162 h h11 h2 h6 h3 h12 h7 h5 h4
theorem c3457 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1007 h _x22 _x23 t _x26 _x33 _x37 _x38 _x39)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c997 h _x22 _x23 _x26 t _x33 _x37 _x38 _x39)
  exact c479 h h1 h0 _x34 _x35 _x31 _x32
theorem c3458 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3457 h t _x23 _x22 _x31 _x33 _x39 _x37 _x38 _x32 _x34 _x35)
  have h1 : ¬ p true 0 4 := fun t => c481 h h0 t _x34 _x36 _x32 _x31
  have h2 : ¬ p true 0 6 := fun t => c501 h t h0 _x40 _x34 _x28 _x32
  exact c1002 h _x22 _x23 h1 h2 _x33 _x37 _x38 _x39
theorem c3459 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3458 h t _x22 _x31 _x40 _x33 _x39 _x37 _x38 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c453 h t h0 _x35 _x31 _x32 _x41
  have h2 : ¬ p true 0 5 := fun t => c439 h t h0 _x28 _x32 _x41 _x40
  have h3 : ¬ p true 0 6 := fun t => c435 h t h0 _x28 _x31 _x40 _x41
  exact c992 h _x22 h1 h2 h3 _x33 _x37 _x38 _x39
theorem c3460 (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3459 h t _x31 _x41 _x40 _x33 _x39 _x37 _x38 _x32 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c421 h t h0 _x32 _x36 _x35 _x40
  have h2 : ¬ p true 0 5 := fun t => c419 h t h0 _x32 _x36 _x34 _x40
  have h3 : ¬ p true 0 2 := fun t => c425 h t h0 _x32 _x41 _x40 _x35
  exact c3072 h h2 h1 h3 _x37 _x33 _x39 _x31 _x38 _x36 _x40 _x34
theorem c3461 (_x9 : p false 1 4) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : ¬ p false 4 6 := fun t => c522 h _x5 _x1 _x9 t h0 h2
  have h4 : ¬ p false 1 5 := fun t => c612 h _x6 _x5 t _x9 h1 h0
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  exact c3460 h h6 h5 _x28 _x40 _x33 _x39 _x37 _x38 _x32 _x34 _x36 _x35
theorem c3462 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c3350 h t _x23 _x22 _x33 _x39 _x30 _x37 _x41 _x38 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c473 h t h0 _x30 _x32 _x36 _x35
  have h2 : ¬ p true 0 6 := fun t => c467 h t h0 _x30 _x28 _x35 _x42
  exact c997 h _x22 _x23 h1 h2 _x33 _x37 _x38 _x39
theorem c3463 (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3462 h t _x22 _x41 _x30 _x33 _x39 _x37 _x38 _x42 _x32 _x36 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  have h3 : ¬ p true 0 6 := fun t => c455 h t h0 _x35 _x40 _x30 _x32
  exact c992 h _x22 h2 h1 h3 _x33 _x37 _x38 _x39
theorem c3464 (_x22 : p true 0 1) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : ¬ p true 0 2 := fun t => c401 h t _x22 _x30 _x40 _x42 _x36
  have h1 : ¬ p true 0 6 := fun t => c399 h t _x22 _x30 _x40 _x35 _x36
  have h2 : ¬ p true 0 4 := fun t => c421 h t _x22 _x32 _x36 _x35 _x40
  have h3 : ¬ p true 0 5 := fun t => c419 h t _x22 _x32 _x36 _x34 _x40
  exact c987 h h0 h2 h3 h1 _x33 _x37 _x38 _x39
theorem c3465 (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x39 : ¬ p true 3 6) (_x37 : ¬ p true 3 4) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x1 : p false 0 1) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : ¬ p false 1 4 := fun t => c3461 h t _x40 _x33 _x39 _x37 _x38 _x32 _x34 _x36 _x35 _x28 _x6 _x5 _x1
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c3464 h t h3 _x40 _x33 _x39 _x37 _x38 _x42 _x32 _x34 _x36 _x35
  have h5 : ¬ p true 4 6 := fun t => c3463 h h4 t h3 _x40 _x33 _x39 _x37 _x38 _x42 _x32 _x36 _x35 _x28
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p false 1 5 := fun t => c528 h _x4 _x1 t h1 h0 h6
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c3458 h t h4 h8 _x40 _x33 _x39 _x37 _x38 _x32 _x34 _x36 _x35 _x28)
  have h10 : ¬ p true 0 5 := fun t => c459 h t h9 _x36 _x32 h3 _x40
  have h11 : ¬ p true 0 4 := fun t => c457 h t h9 _x35 _x42 _x32 h3
  have h12 : ¬ p true 0 6 := fun t => c455 h t h9 _x35 _x40 h3 _x32
  exact c992 h h4 h11 h10 h12 _x33 _x37 _x38 _x39
theorem c3466 (_x34 : p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h h0 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c3354 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c3390 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h4 : ¬ p true 3 5 := fun t => c3416 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p true 3 4 := fun t => c3432 h t h4 h3 h2 _x34 _x36 _x35 h0 _x6 _x5 _x4 _x2 _x1
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : p true 1 3 := Classical.byContradiction (fun t => c3453 h t _x34 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h9 : ¬ p true 3 6 := fun t => c3455 h t h8 h6 h5 h3 _x34 _x36 _x35 h0 _x6 _x5 _x3 _x2 _x1
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p true 2 3 := fun t => c3456 h t h10 h8 h7 h5 h3 h2 _x34 _x35 _x6 _x5 _x2 _x1
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h13 : ¬ p true 4 5 := fun t => c3465 h t h11 h9 h6 h4 h3 h2 _x34 _x36 _x35 h1 _x6 _x5 _x4 _x1
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c518 h _x6 _x1 t h14 h5 h10
  have h16 : ¬ p false 1 5 := fun t => c530 h _x6 _x1 t h14 h7 h10
  have h17 : ¬ p false 4 6 := fun t => c626 h _x6 _x2 h12 h5 h14 t
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h21 : p true 0 1 := Classical.byContradiction (fun t => c3352 h t h11 h9 h19 h18 h6 h20 h3 h4 _x36 _x35 h1)
  have h22 : ¬ p true 0 6 := fun t => c395 h t h21 h18 _x34 _x35 h3
  have h23 : ¬ p true 0 4 := fun t => c409 h t h21 h19 _x35 _x36 h20
  have h24 : ¬ p true 0 5 := fun t => c397 h t h21 h18 _x34 _x36 h3
  have h25 : ¬ p true 0 2 := fun t => c417 h t h21 h19 h3 h20 _x34
  exact c987 h h25 h23 h24 h22 h11 h6 h4 h9
theorem c3467 (_x11 : p false 1 6) (_x8 : p false 1 3) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x7 : ¬ p false 1 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c560 h _x4 _x3 _x8 _x11 _x21 t
  have h1 : ¬ p false 2 5 := fun t => c336 h _x3 _x2 t _x21 _x11 _x8
  have h2 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 _x8
  have h3 : ¬ p false 1 4 := fun t => c444 h _x5 _x2 _x13 t _x11 _x21
  have h4 : ¬ p false 2 6 := fun t => c232 h _x4 _x3 _x8 _x11 t _x13
  exact c3303 h _x21 h3 h1 h2 h0 h4 _x8 _x11 _x7 _x5 _x4 _x2
theorem c3468 (_x37 : p true 3 4) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c767 h _x32 _x28 _x35 _x38 _x37 t
  have h1 : ¬ p true 1 4 := fun t => c839 h _x32 t _x37 _x38 _x35 _x36
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  exact c552 h _x5 _x3 _x8 h3 h2 _x21
theorem c3469 (_x8 : p false 1 3) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c3466 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : ¬ p false 1 6 := fun t => c3467 h t _x8 _x21 h1 h2 _x5 _x4 _x3 _x2
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c3468 h t h5 _x8 _x21 _x38 _x36 _x35 h3 _x5 _x3
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 2 6 := fun t => c158 h _x6 _x1 _x8 h7 h1 t
  have h9 : ¬ p false 1 5 := fun t => c94 h _x5 _x2 h1 h7 _x8 t
  have h10 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 _x8 h7 h1 t
  have h11 : ¬ p false 3 5 := fun t => c634 h _x6 _x2 h1 h7 t _x21
  have h12 : ¬ p false 3 6 := fun t => c636 h _x5 _x2 h1 h7 t _x21
  have h13 : ¬ p false 4 5 := fun t => c502 h _x6 _x1 _x8 h7 t _x21
  have h14 : ¬ p false 4 6 := fun t => c504 h _x5 _x1 _x8 h7 t _x21
  exact c1862 h h9 h10 h11 h13 h4 h8 h12 h14
theorem c3470 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3149 h _x26 t _x22 _x32 _x37 _x31 _x42 _x39 _x41 _x35 _x29)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c1148 h _x22 _x23 t _x26 _x32 _x39 _x41 _x42)
  exact c121 h h1 h0 _x33 _x35 _x31 _x30
theorem c3471 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3470 h t _x23 _x22 _x37 _x31 _x33 _x39 _x41 _x30 _x32 _x29 _x42 _x35)
  have h1 : ¬ p true 0 4 := fun t => c133 h h0 t _x30 _x29 _x33 _x35
  have h2 : ¬ p true 0 3 := fun t => c115 h h0 t _x33 _x28 _x30 _x40
  exact c1158 h _x22 _x23 h2 h1 _x32 _x39 _x41 _x42
theorem c3472 (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x28 : p true 1 2) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x39 : ¬ p true 3 6) (_x41 : ¬ p true 4 6) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3471 h t _x22 _x37 _x31 _x33 _x39 _x41 _x30 _x40 _x32 _x29 _x42 _x35 _x28)
  have h1 : ¬ p true 0 4 := fun t => c85 h t h0 _x33 _x29 _x31 _x40
  have h2 : ¬ p true 0 5 := fun t => c87 h t h0 _x33 _x37 _x30 _x31
  exact c3320 h h2 h1 _x22 _x39 _x41 _x40 _x31 _x37 _x42 _x29 _x32 _x35 _x28
theorem c3473 (_x32 : ¬ p true 1 6) (_x29 : p true 1 3) (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : ¬ p false 4 5 := fun t => c428 h _x2 _x1 h1 h0 t _x13
  have h3 : ¬ p false 1 4 := fun t => c444 h _x5 _x2 _x13 t h1 h0
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h6 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t h4 _x38
  have h7 : ¬ p true 3 6 := fun t => c821 h h5 _x29 t _x36 _x35 h4
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h10 : ¬ p false 2 3 := fun t => c672 h _x5 _x3 t _x13 h8 h0
  have h11 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t h0 h8 _x13
  have h12 : ¬ p false 3 4 := fun t => c184 h _x2 _x1 h1 h9 t _x13
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h16 : p true 0 1 := Classical.byContradiction (fun t => c3472 h t h15 _x28 h14 h13 h7 h6 h5 h4 _x32 _x29 _x42 _x35)
  have h17 : ¬ p true 0 3 := fun t => c55 h t h16 h5 h4 _x35 h13
  have h18 : ¬ p true 0 4 := fun t => c59 h t h16 h14 _x35 h13 h15
  have h19 : ¬ p true 0 5 := fun t => c51 h t h16 h5 h15 h13 _x35
  have h20 : ¬ p true 0 2 := fun t => c57 h t h16 h5 h4 _x38 h13
  exact c1138 h h20 h17 h18 h19 _x32 h7 h6 _x42
theorem c3474 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1059 h _x22 _x23 t _x26 _x30 _x34 _x40 _x41)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1049 h _x22 _x23 _x26 t _x30 _x34 _x40 _x41)
  exact c359 h h1 h0 _x33 _x35 _x31 _x32
theorem c3475 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3474 h t _x23 _x22 _x31 _x33 _x30 _x41 _x40 _x32 _x34 _x35)
  have h1 : ¬ p true 0 6 := fun t => c377 h t h0 _x35 _x33 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c361 h h0 t _x33 _x36 _x32 _x31
  exact c1054 h _x22 _x23 h2 h1 _x30 _x34 _x40 _x41
theorem c3476 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3475 h t _x22 _x31 _x33 _x30 _x41 _x40 _x32 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h2 : ¬ p true 0 5 := fun t => c329 h t h0 _x33 _x39 _x32 _x31
  have h3 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  exact c1044 h _x22 h3 h2 h1 _x30 _x34 _x40 _x41
theorem c3477 (_x31 : p true 1 5) (_x39 : p true 3 6) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3476 h t _x31 _x39 _x33 _x30 _x41 _x40 _x32 _x29 _x38 _x34 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c301 h t h0 _x32 _x36 _x35 _x38
  have h2 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  have h3 : ¬ p true 0 5 := fun t => c283 h t h0 _x29 _x39 _x36 _x35
  have h4 : ¬ p true 0 2 := fun t => c305 h t h0 _x32 _x39 _x38 _x35
  exact c1039 h h4 h1 h3 h2 _x30 _x34 _x40 _x41
theorem c3478 (_x37 : p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 4 5 := fun t => c807 h _x32 _x29 _x37 t _x35 _x36
  have h2 : ¬ p true 4 6 := fun t => c767 h _x32 _x28 _x35 _x38 _x37 t
  have h3 : ¬ p true 1 4 := fun t => c839 h _x32 t _x37 _x38 _x35 _x36
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h6 : ¬ p false 2 3 := fun t => c670 h _x6 _x3 t h0 h4 _x21
  have h7 : ¬ p false 3 6 := fun t => c640 h _x3 _x2 h0 h4 _x21 t
  have h8 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t _x21 h5 h0
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h h6 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  exact c3477 h h11 h10 _x35 h9 h3 h2 h1 _x32 _x29 _x38 _x34 _x36
theorem c3479 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1050 h _x22 _x23 _x26 t _x30 _x34 _x37 _x41)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1060 h _x22 _x23 t _x26 _x30 _x34 _x37 _x41)
  exact c359 h h0 h1 _x33 _x35 _x31 _x32
theorem c3480 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3479 h t _x23 _x22 _x31 _x30 _x41 _x33 _x37 _x32 _x34 _x35)
  have h1 : ¬ p true 0 6 := fun t => c377 h t h0 _x35 _x33 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c361 h h0 t _x33 _x36 _x32 _x31
  exact c1055 h _x22 _x23 h2 h1 _x30 _x34 _x37 _x41
theorem c3481 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3480 h t _x22 _x31 _x30 _x41 _x33 _x37 _x32 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h2 : ¬ p true 0 5 := fun t => c329 h t h0 _x33 _x39 _x32 _x31
  have h3 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  exact c1045 h _x22 h3 h2 h1 _x30 _x34 _x37 _x41
theorem c3482 (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3481 h t _x31 _x30 _x41 _x33 _x39 _x37 _x32 _x29 _x38 _x34 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c301 h t h0 _x32 _x36 _x35 _x38
  have h2 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  have h3 : ¬ p true 0 5 := fun t => c283 h t h0 _x29 _x39 _x36 _x35
  have h4 : ¬ p true 0 2 := fun t => c305 h t h0 _x32 _x39 _x38 _x35
  exact c1040 h h4 h1 h3 h2 _x30 _x34 _x37 _x41
theorem c3483 (_x40 : p true 4 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 _x36 t _x40 _x38
  have h2 : ¬ p true 1 4 := fun t => c845 h _x32 t _x40 _x38 _x33 _x36
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h4 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t _x21 h3 h0
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  exact c3482 h h5 h2 _x35 h1 _x33 _x39 _x37 _x32 _x29 _x38 _x34 _x36
theorem c3484 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1051 h _x22 _x23 _x26 t _x30 _x34 _x37 _x40)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1061 h _x22 _x23 t _x26 _x30 _x34 _x37 _x40)
  exact c359 h h0 h1 _x33 _x35 _x31 _x32
theorem c3485 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3484 h t _x23 _x22 _x31 _x30 _x40 _x33 _x37 _x32 _x34 _x35)
  have h1 : ¬ p true 0 6 := fun t => c377 h t h0 _x35 _x33 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c361 h h0 t _x33 _x36 _x32 _x31
  exact c1056 h _x22 _x23 h2 h1 _x30 _x34 _x37 _x40
theorem c3486 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3485 h t _x22 _x31 _x30 _x40 _x33 _x37 _x32 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h2 : ¬ p true 0 5 := fun t => c329 h t h0 _x33 _x39 _x32 _x31
  have h3 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  exact c1046 h _x22 h3 h2 h1 _x30 _x34 _x37 _x40
theorem c3487 (_x31 : p true 1 5) (_x30 : ¬ p true 1 4) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3486 h t _x31 _x30 _x40 _x33 _x39 _x37 _x32 _x29 _x38 _x34 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c301 h t h0 _x32 _x36 _x35 _x38
  have h2 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  have h3 : ¬ p true 0 5 := fun t => c283 h t h0 _x29 _x39 _x36 _x35
  have h4 : ¬ p true 0 2 := fun t => c305 h t h0 _x32 _x39 _x38 _x35
  exact c1041 h h4 h1 h3 h2 _x30 _x34 _x37 _x40
theorem c3488 (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x3 : p false 0 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 1 5 := fun t => c562 h _x6 _x3 h0 h1 t _x21
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h2 t)
  exact c3487 h h3 _x30 _x35 _x40 _x33 _x39 _x37 _x32 _x29 _x38 _x34 _x36
theorem c3489 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1047 h _x22 _x23 _x26 t _x34 _x37 _x40 _x41)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1057 h _x22 _x23 t _x26 _x34 _x37 _x40 _x41)
  exact c359 h h0 h1 _x33 _x35 _x31 _x32
theorem c3490 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3489 h t _x23 _x22 _x31 _x41 _x40 _x33 _x37 _x32 _x34 _x35)
  have h1 : ¬ p true 0 6 := fun t => c377 h t h0 _x35 _x33 _x29 _x32
  have h2 : ¬ p true 0 3 := fun t => c361 h h0 t _x33 _x36 _x32 _x31
  exact c1052 h _x22 _x23 h2 h1 _x34 _x37 _x40 _x41
theorem c3491 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3490 h t _x22 _x31 _x41 _x40 _x33 _x37 _x32 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 6 := fun t => c335 h t h0 _x35 _x38 _x29 _x32
  have h2 : ¬ p true 0 5 := fun t => c329 h t h0 _x33 _x39 _x32 _x31
  have h3 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  exact c1042 h _x22 h3 h2 h1 _x34 _x37 _x40 _x41
theorem c3492 (_x31 : p true 1 5) (_x41 : ¬ p true 4 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3491 h t _x31 _x41 _x40 _x33 _x39 _x37 _x32 _x29 _x38 _x34 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c301 h t h0 _x32 _x36 _x35 _x38
  have h2 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  have h3 : ¬ p true 0 5 := fun t => c283 h t h0 _x29 _x39 _x36 _x35
  have h4 : ¬ p true 0 2 := fun t => c305 h t h0 _x32 _x39 _x38 _x35
  exact c1037 h h4 h1 h3 h2 _x34 _x37 _x40 _x41
theorem c3493 (_x33 : p true 2 3) (_x39 : p true 3 6) (_x32 : p true 1 6) (_x29 : p true 1 3) (_x21 : p false 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 3 4 := fun t => c3478 h t _x32 _x29 _x21 _x38 _x34 _x36 _x35 _x28 _x6 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 4 5 := fun t => c3483 h t _x33 _x39 h0 _x32 _x29 _x21 _x38 _x34 _x36 _x35 _x28 _x2 _x1
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c3488 h t h2 _x33 _x39 h0 _x32 _x29 _x21 _x38 _x34 _x36 _x35 _x6 _x3)
  have h4 : ¬ p true 4 6 := fun t => c813 h h3 _x29 _x38 _x35 _x36 t
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t _x21 h5 h1
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  exact c3492 h h7 h4 _x35 h2 _x33 _x39 h0 _x32 _x29 _x38 _x34 _x36
theorem c3494 (_x42 : ¬ p true 5 6) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p true 2 4 := fun t => c3466 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h h2 t)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 1 3 := fun t => c3469 h t h4 _x38 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h5 t)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c3473 h t h6 _x42 _x38 h1 _x36 _x35 h3 _x5 _x3 _x2 _x1)
  have h8 : ¬ p true 3 4 := fun t => c3478 h t h7 h6 h4 _x38 h0 _x36 _x35 h3 _x6 _x3 _x2 _x1
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 3 6 := fun t => c636 h _x5 _x2 h1 h9 t h4
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c3493 h t h11 h7 h6 h4 _x38 h0 _x36 _x35 h3 _x6 _x3 _x2 _x1
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 4 6 := fun t => c672 h _x5 _x3 h13 h1 t h4
  have h15 : ¬ p false 4 5 := fun t => c670 h _x6 _x3 h13 h1 t h4
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  exact c785 h h6 h3 _x36 h16 h17 _x38
theorem c3495 (_x11 : p false 1 6) (_x8 : p false 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 6 := fun t => c216 h _x3 _x2 _x13 t _x11 _x8
  have h1 : ¬ p false 2 3 := fun t => c256 h _x6 _x4 _x13 t _x8 _x11
  have h2 : ¬ p false 3 4 := fun t => c214 h _x6 _x2 _x13 t _x8 _x11
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h6 : ¬ p true 1 5 := fun t => c783 h t _x28 _x36 h3 h5 _x38
  have h7 : ¬ p true 1 4 := fun t => c749 h t _x28 h4 _x38 _x42 h3
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h10 : ¬ p false 4 5 := fun t => c96 h _x3 _x2 _x13 t h8 _x8
  have h11 : ¬ p false 3 6 := fun t => c210 h _x6 _x2 _x13 h9 _x8 t
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  exact c2326 h h4 h5 _x38 h13 h12 h3 _x42
theorem c3496 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3474 h t _x23 _x22 _x31 _x33 _x30 _x41 _x40 _x32 _x34 _x35)
  have h1 : ¬ p true 0 3 := fun t => c357 h h0 t _x33 _x28 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c381 h t h0 _x38 _x33 _x28 _x32
  exact c1054 h _x22 _x23 h1 h2 _x30 _x34 _x40 _x41
theorem c3497 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3496 h t _x22 _x31 _x40 _x33 _x41 _x30 _x32 _x42 _x38 _x34 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c329 h t h0 _x33 _x39 _x32 _x31
  have h2 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  have h3 : ¬ p true 0 6 := fun t => c327 h t h0 _x33 _x38 _x31 _x32
  exact c1044 h _x22 h2 h1 h3 _x30 _x34 _x40 _x41
theorem c3498 (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x28 : p true 1 2) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3497 h t _x31 _x40 _x39 _x33 _x41 _x30 _x32 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 _x42 _x35 _x33
  have h2 : ¬ p true 0 2 := fun t => c309 h t h0 _x32 _x42 _x38 _x33
  have h3 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  have h4 : ¬ p true 0 5 := fun t => c299 h t h0 _x32 _x36 _x33 _x38
  exact c1039 h h2 h1 h4 h3 _x30 _x34 _x40 _x41
theorem c3499 (_x37 : p true 3 4) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 1 4 := fun t => c787 h t _x28 _x36 _x42 _x38 _x37
  have h2 : ¬ p true 4 6 := fun t => c767 h _x32 _x28 _x35 _x38 _x37 t
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h5 : ¬ p false 2 3 := fun t => c202 h _x6 _x2 t _x8 h3 h4
  have h6 : ¬ p false 3 6 := fun t => c210 h _x6 _x2 h0 h3 _x8 t
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : ¬ p true 4 5 := fun t => c743 h _x32 _x28 h7 _x37 t _x42
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c96 h _x3 _x2 h0 h10 t _x8
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  exact c3498 h h12 h9 _x28 h8 h7 h2 h1 _x32 _x42 _x38 _x34 _x36 _x35
theorem c3500 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3479 h t _x23 _x22 _x31 _x30 _x41 _x33 _x37 _x32 _x34 _x35)
  have h1 : ¬ p true 0 3 := fun t => c357 h h0 t _x33 _x28 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c381 h t h0 _x38 _x33 _x28 _x32
  exact c1055 h _x22 _x23 h1 h2 _x30 _x34 _x37 _x41
theorem c3501 (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3500 h t _x22 _x30 _x41 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c329 h t h0 _x33 _x39 _x32 _x31
  have h2 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  have h3 : ¬ p true 0 6 := fun t => c327 h t h0 _x33 _x38 _x31 _x32
  exact c1045 h _x22 h2 h1 h3 _x30 _x34 _x37 _x41
theorem c3502 (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x41 : ¬ p true 4 6) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3501 h t _x39 _x30 _x41 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 _x42 _x35 _x33
  have h2 : ¬ p true 0 2 := fun t => c309 h t h0 _x32 _x42 _x38 _x33
  have h3 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  have h4 : ¬ p true 0 5 := fun t => c299 h t h0 _x32 _x36 _x33 _x38
  exact c1040 h h2 h1 h4 h3 _x30 _x34 _x37 _x41
theorem c3503 (_x40 : p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 4 6 := fun t => c747 h _x32 _x28 _x33 _x38 _x40 t
  have h2 : ¬ p true 1 4 := fun t => c845 h _x32 t _x40 _x38 _x33 _x36
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h4 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t h3 h0
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  exact c3502 h h5 h2 _x28 h1 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x36 _x35
theorem c3504 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3484 h t _x23 _x22 _x31 _x30 _x40 _x33 _x37 _x32 _x34 _x35)
  have h1 : ¬ p true 0 3 := fun t => c357 h h0 t _x33 _x28 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c381 h t h0 _x38 _x33 _x28 _x32
  exact c1056 h _x22 _x23 h1 h2 _x30 _x34 _x37 _x40
theorem c3505 (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3504 h t _x22 _x30 _x40 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c329 h t h0 _x33 _x39 _x32 _x31
  have h2 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  have h3 : ¬ p true 0 6 := fun t => c327 h t h0 _x33 _x38 _x31 _x32
  exact c1046 h _x22 h2 h1 h3 _x30 _x34 _x37 _x40
theorem c3506 (_x39 : p true 3 6) (_x30 : ¬ p true 1 4) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3505 h t _x39 _x30 _x40 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 _x42 _x35 _x33
  have h2 : ¬ p true 0 2 := fun t => c309 h t h0 _x32 _x42 _x38 _x33
  have h3 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  have h4 : ¬ p true 0 5 := fun t => c299 h t h0 _x32 _x36 _x33 _x38
  exact c1041 h h2 h1 h4 h3 _x30 _x34 _x37 _x40
theorem c3507 (_x30 : ¬ p true 1 4) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 3 6 := fun t => c210 h _x6 _x2 h0 h1 _x8 t
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  exact c3506 h h3 _x30 _x28 _x40 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x36 _x35
theorem c3508 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3489 h t _x23 _x22 _x31 _x41 _x40 _x33 _x37 _x32 _x34 _x35)
  have h1 : ¬ p true 0 3 := fun t => c357 h h0 t _x33 _x28 _x32 _x42
  have h2 : ¬ p true 0 6 := fun t => c381 h t h0 _x38 _x33 _x28 _x32
  exact c1052 h _x22 _x23 h1 h2 _x34 _x37 _x40 _x41
theorem c3509 (_x22 : ¬ p true 0 1) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3508 h t _x22 _x41 _x40 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c329 h t h0 _x33 _x39 _x32 _x31
  have h2 : ¬ p true 0 3 := fun t => c341 h t h0 _x36 _x32 _x31 _x38
  have h3 : ¬ p true 0 6 := fun t => c327 h t h0 _x33 _x38 _x31 _x32
  exact c1042 h _x22 h2 h1 h3 _x34 _x37 _x40 _x41
theorem c3510 (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3509 h t _x39 _x41 _x40 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 3 := fun t => c307 h t h0 _x32 _x42 _x35 _x33
  have h2 : ¬ p true 0 2 := fun t => c309 h t h0 _x32 _x42 _x38 _x33
  have h3 : ¬ p true 0 6 := fun t => c291 h t h0 _x31 _x38 _x33 _x36
  have h4 : ¬ p true 0 5 := fun t => c299 h t h0 _x32 _x36 _x33 _x38
  exact c1037 h h2 h1 h4 h3 _x34 _x37 _x40 _x41
theorem c3511 (_x33 : p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x8 : p false 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 4 5 := fun t => c3503 h t _x33 _x31 _x37 _x32 _x8 _x42 _x38 _x34 _x36 _x35 _x28 _x2 _x1
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c3507 h t h1 _x33 _x31 _x37 _x32 _x8 _x42 _x38 _x34 _x36 _x35 _x28 _x6 _x2)
  have h3 : ¬ p true 4 6 := fun t => c749 h h2 _x28 _x33 _x38 _x42 t
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 3 6 := fun t => c164 h _x2 _x1 _x8 t h4 h0
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h5 t)
  exact c3510 h h6 h3 _x28 h1 _x33 _x31 _x37 _x32 _x42 _x38 _x34 _x36 _x35
theorem c3512 (_x9 : p false 1 4) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 3 5 := fun t => c46 h _x5 _x1 _x9 _x13 _x12 t
  have h1 : ¬ p false 3 6 := fun t => c166 h _x6 _x1 _x9 _x13 _x12 t
  exact c1862 h _x10 _x14 h0 _x19 _x11 _x15 h1 _x20
theorem c3513 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c1010 h _x22 _x23 t _x26 _x29 _x33 _x37 _x39)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1000 h _x22 _x23 _x26 t _x29 _x33 _x37 _x39)
  exact c471 h h1 h0 _x30 _x31 _x35 _x36
theorem c3514 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3513 h t _x23 _x22 _x39 _x30 _x33 _x31 _x37 _x29 _x36 _x35)
  have h1 : ¬ p true 0 4 := fun t => c473 h h0 t _x30 _x32 _x36 _x35
  have h2 : ¬ p true 0 6 := fun t => c495 h t h0 _x35 _x28 _x30 _x41
  exact c1005 h _x22 _x23 h1 h2 _x29 _x33 _x37 _x39
theorem c3515 (_x22 : ¬ p true 0 1) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3514 h t _x22 _x39 _x30 _x41 _x33 _x31 _x37 _x32 _x29 _x36 _x35 _x28)
  have h1 : ¬ p true 0 5 := fun t => c459 h t h0 _x36 _x32 _x30 _x40
  have h2 : ¬ p true 0 4 := fun t => c457 h t h0 _x35 _x42 _x32 _x30
  exact c3298 h h1 h2 _x22 _x33 _x41 _x31 _x39 _x30 _x37 _x29 _x35
theorem c3516 (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x28 : p true 1 2) (_x41 : p true 4 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x32 : p true 1 6) (_x29 : ¬ p true 1 3) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3515 h t _x39 _x30 _x41 _x40 _x33 _x31 _x37 _x32 _x29 _x42 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c401 h t h0 _x30 _x40 _x42 _x36
  have h2 : ¬ p true 0 6 := fun t => c399 h t h0 _x30 _x40 _x35 _x36
  have h3 : ¬ p true 0 4 := fun t => c421 h t h0 _x32 _x36 _x35 _x40
  have h4 : ¬ p true 0 5 := fun t => c391 h t h0 _x28 _x36 _x41 _x40
  exact c990 h h1 h3 h4 h2 _x29 _x33 _x37 _x39
theorem c3517 (_x29 : ¬ p true 1 3) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c3494 h t _x38 _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1)
  have h1 : ¬ p true 2 4 := fun t => c3466 h t _x36 _x35 _x6 _x5 _x4 _x3 _x2 _x1
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h3 : ¬ p false 1 2 := fun t => c3285 h t _x6 _x1 _x5 _x4 _x3 _x2
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h h3 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : ¬ p false 1 6 := fun t => c3495 h t h5 h0 _x38 h2 _x36 h4 _x6 _x4 _x3 _x2
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c3499 h t h7 h5 h0 _x38 h1 _x36 _x35 h4 _x6 _x3 _x2
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c158 h _x6 _x1 h5 h9 h2 t
  have h11 : ¬ p false 1 5 := fun t => c94 h _x5 _x2 h2 h9 h5 t
  have h12 : ¬ p false 2 5 := fun t => c38 h _x5 _x1 h5 h9 h2 t
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : ¬ p true 2 3 := fun t => c3511 h t h13 h8 h7 h5 h0 _x38 h1 _x36 _x35 h4 _x6 _x2 _x1
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c34 h _x5 _x1 h5 h15 h2 t
  have h17 : ¬ p false 4 6 := fun t => c2437 h _x2 _x1 t h5 h2 h15 h12 h10
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c20 h h17 t)
  have h20 : ¬ p false 1 4 := fun t => c3512 h t h17 h16 h15 h12 h11 h10 h6 h2 _x6 _x5 _x1
  have h21 : p true 1 4 := Classical.byContradiction (fun t => c9 h h20 t)
  have h22 : ¬ p true 3 6 := fun t => c769 h h21 h4 _x35 _x38 t h19
  exact c3516 h h22 h21 h4 h19 h18 h14 h13 h8 h7 _x29 h0 _x36 _x35
theorem c3518 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x29 : p true 1 3) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1059 h _x22 _x23 t _x26 _x30 _x34 _x40 _x41)
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c1049 h _x22 _x23 _x26 t _x30 _x34 _x40 _x41)
  exact c351 h h1 h0 _x29 _x31 _x35 _x36
theorem c3519 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3518 h t _x23 _x22 _x31 _x40 _x41 _x30 _x29 _x34 _x36 _x35)
  have h1 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  have h2 : ¬ p true 0 6 := fun t => c373 h t h0 _x31 _x29 _x33 _x36
  exact c1054 h _x22 _x23 h1 h2 _x30 _x34 _x40 _x41
theorem c3520 (_x22 : ¬ p true 0 1) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3519 h t _x22 _x31 _x40 _x41 _x30 _x33 _x29 _x42 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 6 := fun t => c323 h t h0 _x33 _x29 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c343 h t h0 _x36 _x39 _x29 _x31
  have h3 : ¬ p true 0 3 := fun t => c345 h t h0 _x36 _x42 _x31 _x29
  exact c1044 h _x22 h3 h2 h1 _x30 _x34 _x40 _x41
theorem c3521 (_x31 : p true 1 5) (_x39 : p true 3 6) (_x28 : p true 1 2) (_x40 : ¬ p true 4 5) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c3520 h t _x31 _x39 _x40 _x41 _x30 _x33 _x29 _x42 _x34 _x36 _x35 _x28)
  have h1 : ¬ p true 0 2 := fun t => c285 h t h0 _x29 _x39 _x42 _x35
  have h2 : ¬ p true 0 5 := fun t => c277 h t h0 _x29 _x33 _x36 _x42
  have h3 : ¬ p true 0 6 := fun t => c275 h t h0 _x29 _x33 _x35 _x42
  have h4 : ¬ p true 0 3 := fun t => c289 h t h0 _x31 _x35 _x36 _x39
  exact c1039 h h1 h4 h2 h3 _x30 _x34 _x40 _x41
theorem c3522 (_x37 : p true 3 4) (_x33 : p true 2 3) (_x11 : p false 1 6) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : ¬ p true 1 4 := fun t => c787 h t _x28 _x36 _x42 _x38 _x37
  have h2 : ¬ p true 4 6 := fun t => c777 h _x29 _x28 _x35 _x42 t _x37
  have h3 : ¬ p true 4 5 := fun t => c789 h _x29 _x28 _x36 _x42 t _x37
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h1)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h6 : ¬ p false 3 6 := fun t => c212 h _x3 _x2 h0 h4 _x11 t
  have h7 : ¬ p false 1 5 := fun t => c448 h _x5 _x2 h0 h5 _x11 t
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  exact c3521 h h9 h8 _x28 h3 h2 h1 _x33 _x29 _x42 _x34 _x36 _x35
theorem c3523 (_x10 : p false 1 5) (_x16 : p false 3 4) (_x11 : p false 1 6) (_x29 : p true 1 3) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 4 5 := fun t => c566 h _x6 _x3 _x16 t _x10 _x11
  have h1 : ¬ p false 4 6 := fun t => c448 h _x5 _x2 _x13 t _x11 _x10
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h h0 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c785 h _x29 _x28 _x36 h3 h2 _x38
theorem c3524 (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c1050 h _x22 _x23 _x26 t _x30 _x34 _x37 _x41)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1060 h _x22 _x23 t _x26 _x30 _x34 _x37 _x41)
  exact c363 h h0 h1 _x38 _x31 _x28 _x36
theorem c3525 (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c3524 h t _x23 _x22 _x41 _x30 _x31 _x37 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 3 := fun t => c349 h h0 t _x29 _x28 _x36 _x42
  have h2 : ¬ p true 0 6 := fun t => c373 h t h0 _x31 _x29 _x33 _x36
  exact c1055 h _x22 _x23 h1 h2 _x30 _x34 _x37 _x41
theorem c3526 (_x22 : ¬ p true 0 1) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x39 : p true 3 6) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x29 : p true 1 3) (_x42 : p true 5 6) (_x38 : p true 3 5) (_x34 : ¬ p true 2 4) (_x36 : p true 2 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c3525 h t _x22 _x41 _x30 _x31 _x37 _x33 _x29 _x42 _x38 _x34 _x36 _x28)
  have h1 : ¬ p true 0 6 := fun t => c323 h t h0 _x33 _x29 _x31 _x42
  have h2 : ¬ p true 0 5 := fun t => c343 h t h0 _x36 _x39 _x29 _x31
  have h3 : ¬ p true 0 3 := fun t => c345 h t h0 _x36 _x42 _x31 _x29
  exact c1045 h _x22 h3 h2 h1 _x30 _x34 _x37 _x41
end A5.SevenCert
