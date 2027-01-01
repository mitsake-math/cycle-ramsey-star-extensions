import A5Seven054
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c11966 (_x32 : p true 1 6) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : ¬ p true 3 4 := fun t => c41 h _x23 _x22 _x29 t h0 _x35
  have h2 : ¬ p true 2 3 := fun t => c37 h _x25 _x22 _x29 t _x35 h0
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p true 2 6 := fun t => c421 h _x25 _x22 _x32 t _x35 h0
  have h5 : ¬ p true 5 6 := fun t => c427 h _x25 _x22 _x32 t _x35 h3
  have h6 : ¬ p true 4 6 := fun t => c425 h _x23 _x22 _x32 t h0 _x35
  exact c10025 h h2 _x24 h4 _x27 h1 h5 _x23 h6 _x29
theorem c11967 (_x23 : p true 0 2) (_x11 : p false 1 6) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 3 5 := fun t => c43 h _x25 _x22 _x29 t _x35 h0
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : ¬ p true 2 3 := fun t => c37 h _x25 _x22 _x29 t _x35 h2
  have h4 : ¬ p true 0 3 := fun t => c109 h _x25 t _x29 _x28 _x35 h2
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 3 4 := fun t => c41 h _x23 _x22 _x29 t h2 _x35
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c616 h h6 h8 h5 h10 t _x11
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c11966 h t _x23 h4 _x25 _x22 _x35 _x27 _x29
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c9278 h h0 h1 h3 h9 _x25 h12 h13 _x28 _x35 _x22 _x31 t _x29)
  have h15 : ¬ p true 5 6 := fun t => c389 h _x25 _x22 _x28 _x35 t h14
  have h16 : ¬ p true 2 6 := fun t => c409 h _x25 _x22 _x31 _x35 t h14
  exact c1745 h h4 h3 h9 h1 _x27 h13 h16 h15
theorem c11968 (_x20 : p false 4 6) (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11965 h t _x20 _x15 _x10 _x4 _x1 _x35 _x7 _x27 _x29)
  have h10 : ¬ p true 0 2 := fun t => c11967 h t h9 h0 h1 h2 _x35 h3 _x27 _x29
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c662 h h8 h11 _x15 _x20 t h5
  have h13 : ¬ p false 1 3 := fun t => c338 h h8 h11 _x15 h9 t h5
  exact c8022 h _x4 h6 h13 _x1 _x7 h11 h4 _x15 _x10 h12 h5
theorem c11969 (_x23 : p true 0 2) (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : ¬ p true 2 3 := fun t => c37 h _x25 _x22 _x29 t _x35 h0
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 3 4 := fun t => c41 h _x23 _x22 _x29 t h0 _x35
  have h4 : ¬ p true 1 6 := fun t => c11966 h t _x23 _x24 _x25 _x22 _x35 _x27 _x29
  exact c2555 h h1 h3 _x24 _x36 h4 _x22 h0 h2 _x42 _x27 _x23
theorem c11970 (_x15 : p false 2 6) (_x10 : ¬ p false 1 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x1 : ¬ p false 0 1) (_x35 : p true 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 0 3 := fun t => c109 h h3 t _x29 h2 _x35 h1
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 4 6 := fun t => c11968 h t _x15 _x10 _x4 _x1 _x35 _x7 _x27 _x29
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c389 h h3 h5 h2 _x35 t h12
  have h14 : ¬ p true 2 6 := fun t => c409 h h3 h5 h0 _x35 t h12
  have h15 : ¬ p true 0 2 := fun t => c11969 h t h14 h13 h4 h3 h5 _x35 _x27 _x29
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 4 5 := fun t => c11645 h _x18 _x15 _x1 h6 h16 _x7 t h7 h8 h10
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c1284 h _x1 _x7 t _x10 _x4 h8 h17 h11)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 t _x4 h8 h17 h11)
  exact c338 h h10 h16 _x15 h19 h18 h7
theorem c11971 (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p false 0 4 := fun t => c11961 h t _x1 _x14 _x7 _x27 _x29
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 2 3 := fun t => c37 h h4 h2 _x29 t h1 h0
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c11964 h t _x18 _x1 _x14 _x7 _x27 _x29
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p false 2 6 := fun t => c11970 h t h13 _x18 h3 _x1 h1 _x7 _x27 _x29
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c421 h h4 h2 t h16 h1 h0
  have h18 : ¬ p true 5 6 := fun t => c393 h h4 h2 h7 h16 t h0
  have h19 : ¬ p true 4 6 := fun t => c409 h h4 h2 h14 h1 h16 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h23 : ¬ p true 0 2 := fun t => c11967 h t h20 h14 h4 h2 h1 h7 _x27 _x29
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h23)
  have h25 : ¬ p false 4 5 := fun t => c626 h h10 h24 h6 h8 t h22
  have h26 : ¬ p false 3 4 := fun t => c624 h h12 h24 h6 t h22 h21
  have h27 : ¬ p false 1 3 := fun t => c324 h h12 h24 h6 t h20 h21
  exact c1286 h _x1 _x7 h27 h13 h3 h9 h26 h25
theorem c11972 (_x1 : ¬ p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 0 4 := fun t => c11961 h t _x1 _x14 _x7 _x27 _x29
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c109 h h9 t _x29 h1 h0 h3
  have h11 : ¬ p true 2 3 := fun t => c37 h h9 h7 _x29 t h0 h3
  have h12 : ¬ p true 3 5 := fun t => c43 h h9 h7 _x29 t h0 h4
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p false 3 6 := fun t => c11971 h t _x1 _x14 _x7 _x27 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p true 4 6 := fun t => c773 h _x29 h1 h0 h3 t h15
  have h17 : ¬ p true 5 6 := fun t => c761 h _x29 h1 h4 h3 t h15
  have h18 : ¬ p true 2 6 := fun t => c163 h h9 h7 _x29 h15 t h4
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c1743 h h10 h11 t h12 _x27 h18 h16 h17)
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c11968 h h19 h20 t h8 _x1 h0 _x7 _x27 _x29)
  have h23 : ¬ p true 1 6 := fun t => c771 h t h1 h0 h3 h21 h15
  have h24 : ¬ p false 1 6 := fun t => c360 h h6 h2 h13 h20 t h22
  exact c11 h h24 h23
theorem c11973 (_x20 : p false 4 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : ¬ p false 3 6 := fun t => c528 h _x4 _x1 _x10 h0 t _x20
  have h2 : ¬ p true 3 6 := fun t => c11960 h _x10 _x20 t _x4 _x35 _x27 _x29
  exact c18 h h1 h2
theorem c11974 (_x15 : p false 2 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h6 : ¬ p false 4 6 := fun t => c11973 h t _x10 _x4 h5 h3 _x27 _x29
  have h7 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h8 : ¬ p true 3 6 := fun t => c773 h _x29 h4 h3 h2 h7 t
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c590 h h1 _x4 t _x10 h0 h9
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h12 : ¬ p false 2 3 := fun t => c290 h h1 h5 _x10 h0 t _x15
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p false 1 6 := fun t => c11940 h _x10 h10 t h12 h6 _x15 h9 _x4 _x14 _x7 h11 h0 h1
  have h15 : ¬ p true 1 6 := fun t => c795 h t _x29 h13 h3 h2 h7
  exact c11 h h14 h15
theorem c11975 (_x32 : p true 1 6) (_x36 : p true 2 6) (_x30 : p true 1 4) (_x41 : p true 4 6) (_x10 : p false 1 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 _x40 t
  have h1 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 _x40 _x41 t
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : ¬ p true 3 4 := fun t => c807 h _x32 _x29 t _x40 _x35 _x36
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c3605 h _x40 _x30 _x41 h3 _x32 _x29 t h0 _x36 _x35 _x28
  have h6 : ¬ p false 5 6 := fun t => c534 h _x4 _x1 _x10 t h2 h4
  exact c21 h h6 h5
theorem c11976 (_x10 : p false 1 5) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h2 : ¬ p false 0 2 := fun t => c4881 h _x4 h0 h1 t
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 4 6 := fun t => c11973 h t _x10 _x4 h1 h3 _x27 _x29
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 3 6 := fun t => c773 h _x29 h4 h3 h5 h9 t
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c590 h h7 _x4 t _x10 h6 h11
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p false 2 6 := fun t => c11974 h t _x10 _x4 _x14 _x7 _x27 _x29
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c11975 h t h15 h13 h9 _x10 _x4 h1 h3 h4 h5 _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 4 5 := fun t => c580 h _x4 h0 h11 h17 _x10 t
  have h19 : ¬ p false 3 4 := fun t => c598 h h7 _x4 t h6 _x10 h17
  exact c1472 h h2 _x7 _x14 h14 h12 h19 h18 h8
theorem c11977 (_x11 : ¬ p false 1 6) (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h2 : ¬ p false 0 2 := fun t => c4881 h _x4 h1 _x1 t
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c1166 h t _x9 _x10 _x11 h2 _x12 h5 _x14)
  have h9 : ¬ p true 5 6 := fun t => c791 h h7 _x29 h0 h6 h3 t
  have h10 : ¬ p false 5 6 := fun t => c508 h _x4 _x1 h8 h4 t _x20
  exact c21 h h10 h9
theorem c11978 (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 3 6 := fun t => c843 h _x32 _x30 h0 _x35 _x33 t
  have h4 : ¬ p true 4 6 := fun t => c795 h _x32 _x29 _x33 _x35 h0 t
  have h5 : ¬ p true 5 6 := fun t => c791 h _x32 _x29 _x33 h1 h0 t
  have h6 : ¬ p true 2 6 := fun t => c807 h _x32 _x29 _x37 h0 _x35 t
  exact c3171 h _x22 h2 _x24 h5 h3 _x33 _x31 h0 h6 h4 _x29
theorem c11979 (_x36 : ¬ p true 2 6) (_x41 : ¬ p true 4 6) (_x32 : ¬ p true 1 6) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c1144 h _x22 _x24 _x25 h0 _x32 _x36 _x41 t)
  exact c3737 h _x22 _x40 _x33 _x31 _x37 _x30 _x32 _x29 _x41 h1 _x36 _x35 _x28
theorem c11980 (_x41 : ¬ p true 4 6) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x25 : ¬ p true 0 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x24 : ¬ p true 0 3) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c11978 h t _x22 _x37 _x33 _x30 _x24 _x31 _x35 _x27 _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c11979 h t _x41 h0 _x22 _x37 _x25 _x33 _x30 _x24 _x31 _x35 _x28 h1 _x29)
  have h5 : ¬ p true 3 6 := fun t => c819 h _x31 _x29 t h4 h2 h1
  have h6 : ¬ p true 5 6 := fun t => c801 h _x30 _x29 _x33 h4 t h1
  exact c3149 h h3 _x24 _x22 h0 _x37 _x31 h6 h5 _x41 _x35 _x29
theorem c11981 (_x12 : ¬ p false 2 3) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h3 : ¬ p false 0 2 := fun t => c4881 h _x4 h2 _x1 t
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : ¬ p true 0 3 := fun t => c97 h t h4 h5 h1 h6 _x29
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : ¬ p true 0 4 := fun t => c85 h t h4 h12 _x29 h6 h1
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11977 h t _x12 _x9 _x20 _x10 _x4 _x1 _x14 _x27 _x29)
  have h15 : ¬ p false 3 4 := fun t => c542 h h11 _x1 h14 _x20 t h9
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c41 h h4 t _x29 h16 h1 h8
  have h18 : ¬ p true 1 6 := fun t => c11978 h t h17 h16 h12 h0 h7 h6 h8 _x27 _x29
  have h19 : p true 4 6 := Classical.byContradiction (fun t => c11980 h t h17 h16 h13 h12 h0 h7 h6 h8 _x28 _x27 _x29)
  have h20 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 h8 h1 h19 t
  have h21 : ¬ p true 5 6 := fun t => c797 h h0 _x29 h12 h8 t h19
  have h22 : ¬ p true 2 6 := fun t => c799 h h6 _x29 h12 t h19 h1
  exact c1145 h h17 h7 h13 h10 h18 h22 h20 h21
theorem c11982 (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x38 : ¬ p true 3 5) (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 3 6 := fun t => c819 h h0 _x29 t h3 h2 h1
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h7 : ¬ p false 0 2 := fun t => c4881 h _x4 h6 _x1 t
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c1163 h t _x9 _x10 _x11 h7 h11 _x14 _x15)
  have h15 : ¬ p true 0 4 := fun t => c461 h t h8 h3 h13 h0 h1
  have h16 : ¬ p true 3 4 := fun t => c807 h h13 _x29 t h1 h9 h3
  have h17 : ¬ p false 5 6 := fun t => c508 h _x4 _x1 h14 h10 t _x20
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c11954 h h13 _x38 h18 h0 h3 t _x27 _x29
  have h20 : ¬ p true 2 3 := fun t => c801 h h5 _x29 t h3 h18 h1
  exact c992 h h19 h15 h12 _x27 h20 h16 _x38 h4
theorem c11983 (_x9 : ¬ p false 1 4) (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h2 : ¬ p false 0 2 := fun t => c4881 h _x4 h1 _x1 t
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p true 0 3 := fun t => c97 h t h3 h4 h0 h5 _x29
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c11981 h t _x9 _x20 _x10 _x4 _x1 _x14 _x28 _x27 _x29)
  have h12 : ¬ p true 3 5 := fun t => c5792 h h11 _x29 t h3
  have h13 : ¬ p false 2 6 := fun t => c726 h h10 _x4 _x20 t h11 h8
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c819 h h5 _x29 t h14 h4 h0
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11982 h t h13 h12 _x9 _x20 _x10 _x4 _x1 _x14 _x27 _x29)
  have h17 : ¬ p false 3 4 := fun t => c542 h h10 _x1 h16 _x20 t h8
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 0 1 := fun t => c41 h h3 t _x29 h18 h0 h7
  have h20 : ¬ p true 0 4 := fun t => c99 h t h3 h7 h5 _x29 h18
  have h21 : ¬ p true 4 6 := fun t => c809 h h5 _x29 h18 t h14 h7
  have h22 : ¬ p true 1 6 := fun t => c807 h t _x29 h18 h0 h7 h14
  have h23 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h14 t h0 h18
  exact c1143 h h19 h6 h20 h9 h22 h15 h21 h23
theorem c11984 (_x20 : p false 4 6) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c11983 h t _x20 _x10 _x4 _x1 _x14 _x28 _x27 _x29)
  have h7 : ¬ p false 5 6 := fun t => c524 h h0 _x1 h6 _x20 t h2
  have h8 : ¬ p false 3 6 := fun t => c522 h h5 _x1 h6 _x20 t h2
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  exact c761 h _x29 _x28 h3 h1 h9 h10
theorem c11985 (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h4 : ¬ p false 1 5 := fun t => c11976 h t _x4 _x14 _x7 _x27 _x29
  have h5 : ¬ p false 4 6 := fun t => c11984 h t h4 _x4 h3 _x14 h2 _x27 _x29
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c773 h _x29 h2 h1 h0 h6 t
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h10 : ¬ p false 0 2 := fun t => c4881 h _x4 h9 h3 t
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h13 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h16)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h19 : ¬ p true 3 5 := fun t => c811 h h18 _x29 t h1 h14 h6
  have h20 : ¬ p true 2 3 := fun t => c795 h h18 _x29 t h1 h0 h6
  have h21 : ¬ p true 0 1 := fun t => c425 h h11 t h18 h6 h0 h1
  have h22 : ¬ p true 0 4 := fun t => c453 h t h11 h1 h8 h18 h6
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c992 h h21 h22 h16 _x27 h20 t h19 h7)
  have h25 : ¬ p false 4 5 := fun t => c724 h h15 _x4 t h12 h23 _x15
  have h26 : ¬ p false 1 3 := fun t => c10941 h t h24 h12 h3 h23 _x15 _x27 _x29
  have h27 : ¬ p true 5 6 := fun t => c777 h _x29 h2 h1 t h6 h24
  have h28 : p false 3 4 := Classical.byContradiction (fun t => c1262 h _x7 h26 h4 _x11 h13 t h25 h5)
  have h29 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h27)
  exact c716 h h17 _x4 h28 h23 _x15 h29
theorem c11986 (_x15 : p false 2 6) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h4 : ¬ p false 1 5 := fun t => c11976 h t _x4 _x14 _x7 _x27 _x29
  have h5 : ¬ p false 4 6 := fun t => c11984 h t h4 _x4 h3 _x14 h2 _x27 _x29
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c773 h _x29 h2 h1 h0 h6 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h11 : ¬ p false 0 2 := fun t => c4881 h _x4 h10 h3 t
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11985 h t _x15 _x4 _x14 _x7 _x27 _x29)
  have h17 : ¬ p false 2 3 := fun t => c298 h h15 h3 h16 _x15 t h12
  have h18 : ¬ p false 1 4 := fun t => c592 h h15 _x4 t h16 h8 h12
  have h19 : ¬ p false 4 5 := fun t => c540 h _x4 h3 h16 h8 h12 t
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c1482 h h11 _x7 h17 _x14 h18 t h19 h5)
  have h22 : ¬ p true 5 6 := fun t => c793 h h9 _x29 h20 h13 h6 t
  have h23 : ¬ p false 5 6 := fun t => c546 h _x4 h3 h16 t h12 h21
  exact c21 h h23 h22
theorem c11987 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : ¬ p false 0 2 := fun t => c4881 h _x4 h3 h0 t
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p false 1 5 := fun t => c11976 h t _x4 _x14 _x7 _x27 _x29
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p false 4 6 := fun t => c11984 h t h8 _x4 h0 _x14 h2 _x27 _x29
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c773 h _x29 h2 h1 h4 h11 t
  have h13 : ¬ p false 2 6 := fun t => c11986 h t _x4 _x14 _x7 _x27 _x29
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 3 4 := fun t => c809 h h9 _x29 t h11 h14 h1
  have h16 : ¬ p true 0 1 := fun t => c413 h h7 t h9 h4 h11 h14
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c11848 h h14 h9 h16 h1 h12 t h11 h2 _x27 _x29)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h19 : ¬ p true 1 6 := fun t => c461 h h17 h7 h14 t h9 h4
  have h20 : ¬ p true 5 6 := fun t => c437 h h17 h7 h2 h9 t h11
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  exact c546 h _x4 h0 h21 h22 h5 h18
theorem c11988 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x15 : p false 2 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c292 h t _x1 _x10 _x17 _x18 _x15
  have h1 : ¬ p false 4 5 := fun t => c532 h _x3 _x1 _x10 t _x20 _x18
  exact c1486 h h0 _x7 _x12 _x14 _x4 _x9 _x16 h1
theorem c11989 (_x15 : p false 2 6) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c570 h _x6 _x3 _x17 _x10 t _x20
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : ¬ p false 3 4 := fun t => c526 h _x6 _x1 _x10 _x17 t _x20
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p false 2 3 := fun t => c290 h _x6 _x1 _x10 _x17 t _x15
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p false 3 6 := fun t => c11988 h t h4 _x15 h0 h2 _x10 _x20 _x4 _x1 _x14 _x7 _x3 _x17
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 1 6 := fun t => c843 h t h1 _x40 h3 h5 h7
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c544 h _x3 _x1 h9 _x20 t _x17
  have h11 : ¬ p false 0 2 := fun t => c340 h _x3 t _x15 h9 _x10 _x17
  exact c1486 h h11 _x7 h4 _x14 _x4 h0 h2 h10
theorem c11990 (_x10 : p false 1 5) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c11987 h t _x14 _x7 _x27 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p false 3 4 := fun t => c526 h h7 h1 _x10 h6 t _x20
  have h9 : ¬ p false 1 4 := fun t => c570 h h7 h4 h6 _x10 t _x20
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : ¬ p false 2 6 := fun t => c11989 h t _x10 _x20 h0 h1 _x14 _x7 h4 h5 h6 h7
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : ¬ p true 3 6 := fun t => c821 h h11 _x29 t h13 h2 h5
  have h15 : ¬ p true 5 6 := fun t => c789 h _x29 h3 h13 t h5 h10
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p false 4 5 := fun t => c532 h h4 h1 _x10 t _x20 h16
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c1476 h t _x7 _x14 h12 h0 h9 h8 h18)
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c1466 h _x7 t _x14 h12 h0 h9 h8 h18)
  exact c296 h h19 h1 _x10 h17 h16 h20
theorem c11991 (_x33 : p true 2 3) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x31 : p true 1 5) (_x20 : p false 4 6) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c37 h _x25 t _x29 _x33 _x35 h0
  have h5 : ¬ p true 0 2 := fun t => c85 h _x25 t _x33 _x29 _x31 h0
  have h6 : ¬ p true 3 4 := fun t => c11978 h _x32 h4 t _x33 _x30 _x24 _x31 _x35 _x27 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  exact c662 h h3 h7 _x15 _x20 h8 h1
theorem c11992 (_x23 : p true 0 2) (_x33 : ¬ p true 2 3) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : ¬ p true 0 3 := fun t => c109 h _x25 t _x29 _x28 _x35 h0
  have h2 : ¬ p true 3 5 := fun t => c73 h _x25 _x23 _x28 _x29 t h0
  have h3 : ¬ p true 3 4 := fun t => c99 h _x25 _x23 _x35 _x31 _x29 t
  have h4 : ¬ p true 4 6 := fun t => c453 h _x25 _x23 _x35 _x31 _x32 t
  have h5 : ¬ p true 2 6 := fun t => c461 h _x25 _x23 t _x32 _x31 h0
  have h6 : ¬ p true 5 6 := fun t => c457 h _x25 _x23 _x35 t _x32 _x30
  exact c1743 h h1 _x33 h3 h2 _x27 h5 h4 h6
theorem c11993 (_x11 : ¬ p false 1 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11990 h t _x20 _x14 _x7 _x27 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 4 := fun t => c11987 h t _x14 _x7 _x27 _x29
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c109 h h6 t _x29 h3 h4 h2
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h15 : ¬ p true 2 3 := fun t => c11991 h t h14 _x30 _x15 h1 _x20 h7 h6 h4 _x27 _x29
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 4 5 := fun t => c678 h h13 h9 h16 _x15 _x20 t
  have h18 : ¬ p true 0 2 := fun t => c11992 h t h15 h14 _x30 h1 h6 h4 h3 _x27 _x29
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h18)
  have h20 : ¬ p false 3 4 := fun t => c662 h h13 h19 _x15 _x20 t h10
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c1266 h _x7 t h0 _x11 h5 h11 h20 h17)
  exact c10941 h h22 h21 h10 h8 h16 _x15 _x27 _x29
theorem c11994 (_x41 : ¬ p true 4 6) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x24 : ¬ p true 0 3) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c3472 h _x22 _x37 _x28 _x31 _x33 t _x41 _x30 _x40 _x32 _x29 _x42 _x35)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1154 h _x22 _x23 _x24 h0 _x32 t _x41 _x42)
  exact c821 h _x30 _x29 h1 h2 _x35 _x40
theorem c11995 (_x41 : p true 4 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x37 : p true 3 4) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x31 : p true 1 5) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 _x40 _x41 t
  have h1 : ¬ p true 2 6 := fun t => c809 h _x31 _x29 _x37 _x41 t _x35
  exact c11849 h _x33 h1 _x30 _x31 _x22 _x35 _x23 h0 _x41 _x40 _x29
theorem c11996 (_x30 : p true 1 4) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c11990 h t _x20 _x14 _x7 _x27 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 4 := fun t => c11987 h t _x14 _x7 _x27 _x29
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : ¬ p true 0 3 := fun t => c109 h h6 t _x29 h3 h4 h2
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11993 h t _x30 _x15 _x20 _x14 _x7 _x27 _x29)
  have h14 : ¬ p false 2 3 := fun t => c298 h h12 h8 h13 _x15 t h9
  have h15 : ¬ p false 3 4 := fun t => c542 h h12 h8 h13 _x20 t h9
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h18 : ¬ p true 0 1 := fun t => c37 h h6 t _x29 h16 h4 h2
  have h19 : ¬ p true 0 2 := fun t => c85 h h6 t h16 _x29 h1 h2
  have h20 : ¬ p true 1 6 := fun t => c11991 h h16 t _x30 _x15 h1 _x20 h7 h6 h4 _x27 _x29
  have h21 : ¬ p true 4 6 := fun t => c11995 h t h19 h18 h17 h16 _x30 h1 h4 h3 h2 _x29
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c11994 h h21 t h20 h19 h18 h17 h16 _x30 h1 h7 h4 h3 h2 _x29)
  have h23 : ¬ p true 2 6 := fun t => c805 h h1 _x29 h17 h10 t h22
  exact c3737 h h18 h2 h16 h1 h17 _x30 h20 _x29 h21 h22 h23 h4 h3
theorem c11997 (_x9 : p false 1 4) (_x20 : p false 4 6) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c524 h h0 _x1 _x9 _x20 t h2
  have h7 : ¬ p false 3 6 := fun t => c522 h h5 _x1 _x9 _x20 t h2
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h7 t)
  exact c761 h _x29 _x28 h3 h1 h8 h9
theorem c11998 (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x10 : ¬ p false 1 5) (_x20 : p false 4 6) (_x25 : p true 0 4) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 3 6 := fun t => c821 h h1 _x29 t h3 h2 h0
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h11 : ¬ p true 3 4 := fun t => c807 h h10 _x29 t h0 h2 h3
  have h12 : ¬ p true 0 2 := fun t => c461 h _x25 t h3 h10 h5 h0
  have h13 : ¬ p true 0 1 := fun t => c421 h _x25 t h10 h3 h2 h0
  have h14 : ¬ p true 3 5 := fun t => c815 h h10 _x29 t h0 h7 h3
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c3457 h h8 h12 h13 h5 t h4 h11 h14 h10 h7 h2)
  have h18 : ¬ p true 5 6 := fun t => c801 h h1 _x29 h17 h3 t h0
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h20 : ¬ p false 1 3 := fun t => c504 h h9 _x1 t h15 _x20 h19
  have h21 : ¬ p false 2 3 := fun t => c624 h h9 h16 t h15 _x20 h19
  exact c1162 h h20 _x9 _x10 _x11 h21 h6 _x14 _x15
theorem c11999 (_x20 : p false 4 6) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c11987 h t _x14 _x7 _x27 _x29
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 5 := fun t => c11990 h t _x20 _x14 _x7 _x27 _x29
  have h10 : ¬ p false 1 4 := fun t => c11997 h t _x20 h2 h3 _x27 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p false 2 6 := fun t => c11996 h h11 t _x20 _x14 _x7 _x27 _x29
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11998 h t h12 h10 h9 _x20 h1 h2 _x14 _x27 _x29)
  have h15 : ¬ p false 4 5 := fun t => c544 h h4 h2 h14 _x20 t h6
  have h16 : ¬ p false 3 4 := fun t => c542 h h8 h2 h14 _x20 t h6
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c1476 h t _x7 _x14 h12 h0 h10 h16 h15)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c1466 h _x7 t _x14 h12 h0 h10 h16 h15)
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h20 : ¬ p false 5 6 := fun t => c308 h h17 h2 h14 t h6 h18
  have h21 : ¬ p true 5 6 := fun t => c789 h _x29 h3 h13 t h5 h19
  exact c21 h h20 h21
theorem c12000 (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 4 6 := fun t => c11999 h t _x14 _x7 _x27 _x29
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c773 h _x29 h2 h1 h0 h4 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c11987 h t _x14 _x7 _x27 _x29
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c612 h h9 h11 _x10 _x9 t h6
  have h13 : ¬ p false 4 5 := fun t => c11452 h h6 _x14 h8 _x9 _x2 _x7 t _x27 _x29
  exact c1483 h _x2 _x7 _x12 _x14 h7 h12 h13 h3
theorem c12001 (_x10 : p false 1 5) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 4 6 := fun t => c11999 h t _x14 _x7 _x27 _x29
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c773 h _x29 h2 h1 h0 h4 t
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c11987 h t _x14 _x7 _x27 _x29
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 0 2 := fun t => c292 h t h9 _x10 h10 h6 _x15
  have h13 : ¬ p false 2 3 := fun t => c290 h h11 h9 _x10 h10 t _x15
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p true 3 5 := fun t => c73 h h8 h14 h2 _x29 t h0
  have h16 : ¬ p false 1 4 := fun t => c12000 h t h13 h12 _x10 _x14 _x7 _x27 _x29
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c1485 h h12 _x7 h13 _x14 h7 h16 t h3)
  exact c7039 h h16 h12 h6 _x14 _x7 h1 h13 _x10 h17 h3 h9 h15 _x27
theorem c12002 (_x33 : p true 2 3) (_x31 : p true 1 5) (_x39 : ¬ p true 3 6) (_x41 : p true 4 6) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : ¬ p true 0 1 := fun t => c37 h _x25 t _x29 _x33 _x35 h0
  have h4 : ¬ p true 0 2 := fun t => c85 h _x25 t _x33 _x29 _x31 h0
  have h5 : ¬ p true 2 6 := fun t => c799 h _x31 _x29 _x33 t _x41 h0
  have h6 : ¬ p true 1 6 := fun t => c795 h t _x29 _x33 _x35 h0 _x41
  have h7 : ¬ p true 5 6 := fun t => c793 h _x31 _x29 _x33 h1 _x41 t
  exact c1155 h h3 h4 _x24 h2 h6 h5 _x39 h7
theorem c12003 (_x9 : p false 1 4) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p false 0 4 := fun t => c11987 h t _x14 _x7 _x27 _x29
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 3 := fun t => c109 h h6 t _x29 h8 h4 h7
  have h10 : ¬ p false 4 6 := fun t => c11999 h t _x14 _x7 _x27 _x29
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p true 3 6 := fun t => c773 h _x29 h8 h4 h7 h11 t
  have h13 : ¬ p false 1 5 := fun t => c12001 h t _x15 _x14 _x7 _x27 _x29
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c12002 h t h14 h12 h11 h9 h6 h4 _x27 _x29
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c298 h h3 h1 t _x15 h16 h0
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h19 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h21 : ¬ p false 4 5 := fun t => c518 h h20 h1 _x9 t h0 h18
  have h22 : ¬ p false 3 4 := fun t => c170 h h20 h1 _x9 t h16 _x15
  have h23 : p false 1 3 := Classical.byContradiction (fun t => c1264 h _x7 t h13 h17 h5 h19 h21 h10)
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  exact c10941 h h23 h24 h0 h1 h16 _x15 _x27 _x29
theorem c12004 (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p false 4 6 := fun t => c11999 h t _x14 _x7 _x27 _x29
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c773 h _x29 h2 h1 h0 h4 t
  have h6 : ¬ p false 0 4 := fun t => c11987 h t _x14 _x7 _x27 _x29
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c109 h h7 t _x29 h2 h1 h0
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h14)
  have h16 : ¬ p false 1 5 := fun t => c12001 h t _x15 _x14 _x7 _x27 _x29
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c12002 h t h17 h5 h4 h8 h7 h1 _x27 _x29
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 1 6 := fun t => c298 h h15 h9 t _x15 h19 h11
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 0 2 := fun t => c453 h h7 t h1 h17 h21 h4
  have h23 : ¬ p true 3 5 := fun t => c811 h h21 _x29 t h1 h13 h4
  have h24 : ¬ p false 1 4 := fun t => c12003 h t _x15 _x14 _x7 _x27 _x29
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h22)
  have h26 : p true 1 4 := Classical.byContradiction (fun t => c9 h h24 t)
  have h27 : ¬ p false 4 5 := fun t => c11678 h _x14 h5 h9 h4 h10 h25 _x7 t _x27 _x29
  have h28 : p false 1 3 := Classical.byContradiction (fun t => c1264 h _x7 t h16 h20 h6 h12 h27 h3)
  have h29 : ¬ p true 3 4 := fun t => c10941 h h28 t h11 h9 h19 _x15 _x27 _x29
  have h30 : ¬ p false 5 6 := fun t => c276 h h15 h9 h28 h19 _x15 t
  have h31 : ¬ p true 5 6 := fun t => c3711 h h0 h26 h2 h18 h5 h17 h23 h13 h21 h29 h4 t h1
  exact c21 h h30 h31
theorem c12005 (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c612 h _x6 _x5 _x10 _x9 t _x18
  have h1 : ¬ p false 4 5 := fun t => c518 h _x6 _x1 _x9 t _x17 _x18
  exact c1463 h _x7 _x12 _x14 _x15 _x4 h0 h1 _x20
theorem c12006 (_x12 : ¬ p false 2 3) (_x10 : p false 1 5) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x18 : p false 3 6) (_x20 : ¬ p false 4 6) (_x4 : ¬ p false 0 4) (_x1 : p false 0 1) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x17 : p false 3 5) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c12005 h t _x12 _x10 _x15 _x18 _x20 _x4 _x1 _x14 _x7 _x17 _x6 _x5
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1465 h _x7 _x12 _x14 _x15 _x4 h0 t _x20)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c1464 h _x7 _x12 _x14 _x15 _x4 h0 t _x20)
  exact c530 h _x6 _x1 _x10 h2 h1 _x18
theorem c12007 (_x9 : p false 1 4) (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h3 : ¬ p false 0 4 := fun t => c11987 h t _x14 _x7 _x27 _x29
  have h4 : ¬ p false 4 6 := fun t => c11999 h t _x14 _x7 _x27 _x29
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h9 : ¬ p true 3 6 := fun t => c773 h _x29 h7 h6 h5 h8 t
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c12004 h t _x14 _x7 _x27 _x29
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12006 h t _x10 h13 h11 h10 h4 h3 h2 _x14 _x7 h1 h0)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h16 : ¬ p false 3 4 := fun t => c612 h h0 h13 _x10 _x9 t h10
  have h17 : ¬ p false 4 5 := fun t => c518 h h0 h2 _x9 t h1 h10
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c1473 h t _x7 _x14 h11 h3 h16 h17 h4)
  exact c11070 h h6 h5 h10 h18 h8 h19 h14 h15 _x29
theorem c12008 (_x2 : p false 0 2) (_x30 : p true 1 4) (_x12 : p false 2 3) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x41 : p true 4 6) (_x1 : p false 0 1) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 _x36 _x41 h0 t
  have h2 : ¬ p true 3 6 := fun t => c773 h _x29 _x28 _x35 h0 _x41 t
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 5 6 := fun t => c296 h _x2 _x1 _x10 t h3 _x12
  have h7 : ¬ p false 1 6 := fun t => c326 h h5 _x2 _x12 h4 _x10 t
  have h8 : ¬ p true 3 4 := fun t => c11070 h _x35 h0 h3 t _x41 _x2 _x12 _x36 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  exact c3605 h h0 _x30 _x41 h8 h10 _x29 h9 h1 _x36 _x35 _x28
theorem c12009 (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c12004 h t _x14 _x7 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 4 6 := fun t => c11999 h t _x14 _x7 _x27 _x29
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : ¬ p true 3 6 := fun t => c773 h _x29 h4 h3 h2 h6 t
  have h8 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c11987 h t _x14 _x7 _x27 _x29
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12006 h t _x10 h14 h0 h8 h5 h9 h10 _x14 _x7 h11 h12)
  have h16 : ¬ p false 1 4 := fun t => c12007 h t _x10 _x14 _x7 _x27 _x29
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : ¬ p false 0 2 := fun t => c12008 h t h17 h15 _x10 h1 h6 h10 h3 h4 _x27 _x29
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c1475 h h18 _x7 _x14 h0 h9 h16 t h5)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1474 h h18 _x7 _x14 h0 h9 h16 t h5)
  exact c530 h h12 h10 _x10 h20 h19 h8
theorem c12010 (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c11972 h t _x14 _x7 _x27 _x29)
  have h8 : ¬ p false 0 4 := fun t => c11987 h t _x14 _x7 _x27 _x29
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c109 h h9 t _x29 h0 h6 h1
  have h11 : ¬ p false 4 6 := fun t => c11999 h t _x14 _x7 _x27 _x29
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c773 h _x29 h0 h6 h1 h12 t
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c12004 h t _x14 _x7 _x27 _x29
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h17 : ¬ p true 3 5 := fun t => c785 h _x29 h0 h16 h12 h1 t
  have h18 : ¬ p false 1 5 := fun t => c12009 h t _x14 _x7 _x27 _x29
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h20 : ¬ p true 2 3 := fun t => c12002 h t h19 h13 h12 h10 h9 h6 _x27 _x29
  have h21 : ¬ p true 3 4 := fun t => c809 h h19 _x29 t h12 h16 h6
  have h22 : ¬ p true 0 1 := fun t => c409 h h9 t h19 h6 h16 h12
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h20)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h25 : p true 0 2 := Classical.byContradiction (fun t => c997 h h22 t h4 _x27 h20 h21 h17 h13)
  have h26 : ¬ p true 1 6 := fun t => c453 h h9 h25 h6 h19 t h12
  have h27 : ¬ p true 5 6 := fun t => c437 h h9 h25 h0 h19 t h12
  have h28 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h26)
  have h29 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h27)
  have h30 : ¬ p false 1 4 := fun t => c616 h h3 h5 h2 h24 t h28
  have h31 : ¬ p false 4 5 := fun t => c538 h h5 h7 h28 h14 h24 t
  have h32 : ¬ p false 0 2 := fun t => c308 h t h7 h28 h29 h2 h23
  exact c1474 h h32 _x7 _x14 h15 h8 h30 h31 h11
theorem c12011 (_x41 : ¬ p true 4 6) (_x31 : ¬ p true 1 5) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x35 : ¬ p true 2 5) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : ¬ p true 3 6 := fun t => c11484 h t _x31 _x38 _x22 _x37 _x41 _x30 _x23 _x27 _x29
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c1909 h h0 _x31 _x35 _x38 _x27 t h1 _x41)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c1908 h h0 _x31 _x35 _x38 _x27 t h1 _x41)
  exact c219 h _x25 _x23 h3 h2 _x29 _x37
theorem c12012 (_x23 : p true 0 2) (_x33 : p true 2 3) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h1 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 _x28 _x33 t h0
  have h2 : ¬ p true 2 5 := fun t => c37 h _x25 _x22 _x29 _x33 t h0
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p true 1 5 := fun t => c69 h _x23 _x22 t h0 _x37 _x33
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c12011 h t h4 _x23 h1 h2 _x30 _x37 _x25 _x22 _x27 _x29)
  have h6 : ¬ p true 3 6 := fun t => c165 h _x23 _x22 _x29 t h5 h3
  have h7 : ¬ p true 2 6 := fun t => c161 h _x23 _x22 _x29 _x37 h5 t
  exact c10744 h _x23 _x28 _x25 h6 _x37 h7 h5 _x30 _x22 _x33 _x27 _x29
theorem c12013 (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) : False := by
  have h0 : ¬ p false 1 6 := fun t => c340 h _x3 _x2 _x15 t _x10 _x17
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c1281 h _x1 _x7 _x8 h0 _x4 _x13 _x16 t)
  exact c664 h _x3 _x2 _x15 _x20 h1 _x17
theorem c12014 (_x10 : p false 1 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 _x27 _x29)
  have h4 : ¬ p false 3 4 := fun t => c688 h h1 h2 t _x20 _x15 h3
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h7 : ¬ p false 0 4 := fun t => c692 h t h2 h6 h3 _x15 _x20
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 1 3 := fun t => c350 h h12 h2 t _x10 h3 _x15
  have h14 : ¬ p false 1 4 := fun t => c570 h h12 h2 h6 _x10 t _x20
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p false 0 2 := fun t => c12013 h t h13 _x10 h4 h7 _x15 _x1 _x20 _x7 h2 h6 h11
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h h16 t)
  have h18 : ¬ p true 2 3 := fun t => c12012 h h17 t h15 h5 h8 h9 h10 _x27 _x29
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 4 5 := fun t => c674 h h12 h2 h19 h3 t _x20
  have h21 : ¬ p false 1 6 := fun t => c360 h h1 h2 h19 _x15 t _x10
  exact c1281 h _x1 _x7 h13 h21 h7 h11 h4 h20
theorem c12015 (_x2 : p false 0 2) (_x10 : ¬ p false 1 5) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 4 := fun t => c692 h t _x3 _x17 _x14 _x15 _x20
  have h1 : ¬ p false 4 5 := fun t => c664 h _x3 _x2 _x15 _x20 t _x17
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8022 h h0 _x13 t _x1 _x7 _x2 _x3 _x15 _x10 _x16 _x17)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c1276 h _x1 _x7 _x10 t h0 _x13 _x16 h1)
  exact c334 h _x6 _x2 _x14 _x17 h2 h3
theorem c12016 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 _x27 _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h4 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p false 0 4 := fun t => c692 h t h1 h3 h0 _x15 _x20
  have h9 : ¬ p false 3 4 := fun t => c688 h h7 h1 t _x20 _x15 h0
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : ¬ p false 1 5 := fun t => c12014 h t _x15 _x1 _x20 _x7 _x27 _x29
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p false 0 2 := fun t => c12015 h t h11 h9 _x15 _x1 _x20 h0 _x7 h1 h3 h4 h5
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c85 h h10 h14 t _x29 h12 h2
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 4 5 := fun t => c674 h h5 h1 h16 h0 t _x20
  exact c11822 h h11 h16 _x1 h9 h8 h0 h17 _x7 h4 h5 h7
theorem c12017 (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c646 h _x6 t _x14 _x17 _x16 _x20
  have h1 : ¬ p false 2 3 := fun t => c730 h _x6 _x5 _x14 t _x16 _x20
  have h2 : ¬ p false 1 3 := fun t => c610 h _x6 _x5 _x10 t _x16 _x20
  exact c1180 h _x1 h2 _x9 _x11 h0 h1 _x13 _x15
theorem c12018 (_x4 : p false 0 4) (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 1 4 := fun t => c570 h h0 h1 h2 _x10 t _x20
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 2 6 := fun t => c12016 h t _x1 _x20 _x7 _x27 _x29
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 _x27 _x29)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h10 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c572 h _x4 h1 h2 _x10 t _x20
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c815 h h15 _x29 t h9 h11 h6
  have h17 : ¬ p false 3 4 := fun t => c12017 h t h14 h3 _x10 h5 _x1 _x20 h7 h2 h10 h0 h13
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c789 h _x29 h8 h6 t h9 h18
  have h20 : ¬ p true 2 5 := fun t => c807 h h15 _x29 h18 h9 t h6
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h22 : ¬ p false 2 3 := fun t => c676 h _x4 h1 t h7 h21 _x20
  have h23 : ¬ p false 1 3 := fun t => c556 h _x4 h1 t _x10 h21 _x20
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h22 t)
  have h25 : p false 0 2 := Classical.byContradiction (fun t => c1180 h _x1 h23 h3 h14 t h22 h10 h5)
  have h26 : ¬ p true 1 5 := fun t => c861 h h15 t h9 h18 h24 h6
  have h27 : ¬ p false 3 6 := fun t => c648 h _x4 h25 h7 h2 t _x20
  have h28 : ¬ p true 3 6 := fun t => c3783 h h26 h16 h8 h18 h11 h6 h4 t h24 h15 h19 h20
  exact c18 h h27 h28
theorem c12019 (_x16 : p false 3 4) (_x10 : p false 1 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c570 h _x6 _x3 _x17 _x10 t _x20
  have h1 : ¬ p false 1 6 := fun t => c568 h _x5 _x3 _x16 _x20 t _x10
  exact c12017 h _x16 h1 h0 _x10 _x15 _x1 _x20 _x14 _x17 _x13 _x6 _x5
theorem c12020 (_x33 : p true 2 3) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x10 : p false 1 5) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 3 6 := fun t => c163 h _x25 _x22 _x29 t _x36 h0
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 _x27 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h6 : ¬ p true 1 6 := fun t => c179 h _x25 _x22 t _x36 _x33 _x37
  have h7 : ¬ p true 0 2 := fun t => c12012 h t _x33 _x30 _x37 _x25 _x22 h4 _x27 _x29
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  exact c332 h h5 h9 h3 _x10 h8 h2
theorem c12021 (_x10 : p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c12016 h t _x1 _x20 _x7 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 _x27 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h8 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c570 h h10 h5 h7 _x10 t _x20
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p false 0 4 := fun t => c12018 h t _x10 _x1 _x20 _x7 _x27 _x29
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 3 6 := fun t => c163 h h16 h2 _x29 t h1 h9
  have h18 : ¬ p true 5 6 := fun t => c393 h h16 h2 h4 h1 t h6
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : ¬ p false 3 4 := fun t => c12019 h t _x10 h0 _x1 _x20 h3 h5 h7 h8 h10 h12
  have h22 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h23 : ¬ p true 2 3 := fun t => c12020 h t h22 h16 h14 _x10 h1 h2 _x7 _x27 _x29
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h25 : ¬ p false 1 6 := fun t => c358 h h10 h5 h24 h3 _x10 t
  have h26 : p false 1 3 := Classical.byContradiction (fun t => c8033 h h15 _x1 h7 t _x7 h3 h24 h5 h20 h25 h10 h21)
  have h27 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  have h28 : ¬ p false 0 2 := fun t => c330 h h10 t h3 _x10 h26 h19
  have h29 : ¬ p true 0 2 := fun t => c219 h h16 t h1 h27 _x29 h22
  exact c2 h h28 h29
theorem c12022 (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c614 h _x6 _x5 _x17 t _x9 _x20
  have h1 : ¬ p false 1 6 := fun t => c592 h _x5 _x4 _x9 t _x18 _x17
  exact c1175 h _x1 h0 _x10 h1 _x2 _x12 _x13 _x15
theorem c12023 (_x12 : ¬ p false 2 3) (_x2 : ¬ p false 0 2) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c12022 h t _x12 _x2 _x4 _x18 _x10 _x15 _x1 _x20 _x17 _x13 _x6 _x5
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c1185 h _x1 t h0 _x10 _x2 _x12 _x13 _x15)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1170 h _x1 h0 _x10 t _x2 _x12 _x13 _x15)
  exact c606 h _x5 _x4 _x20 h2 h1 _x17
theorem c12024 (_x4 : p false 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c648 h _x4 t _x14 _x17 _x18 _x20
  have h1 : ¬ p false 2 3 := fun t => c728 h _x5 _x4 _x20 _x18 t _x14
  exact c12023 h h1 h0 _x5 _x4 _x18 _x10 _x15 _x1 _x20 _x17 _x13 _x6
theorem c12025 (_x2 : p false 0 2) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x18 : p false 3 6) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x14 : p false 2 5) (_x7 : ¬ p false 1 2) (_x3 : p false 0 3) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x34 : p true 2 4) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p false 3 4 := fun t => c9896 h t _x34 _x14 h1 _x2 _x3 h0 _x17 _x40 _x20
  have h3 : ¬ p false 4 5 := fun t => c652 h _x3 _x2 _x14 t _x20 _x18
  have h4 : ¬ p false 1 6 := fun t => c9941 h t _x7 h2 _x13 _x21 _x4 h3 _x14 _x2 _x3 _x1 _x18
  exact c1276 h _x1 _x7 _x10 h4 _x4 _x13 h2 h3
theorem c12026 (_x1 : ¬ p false 0 1) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 _x27 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 2 6 := fun t => c12016 h t _x1 _x20 _x7 _x27 _x29
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c15 h h11 t)
  have h13 : ¬ p false 1 5 := fun t => c12021 h t _x1 _x20 _x7 _x27 _x29
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 3 6 := fun t => c819 h h14 _x29 t h12 h6 h3
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c12024 h t h16 h13 h11 _x1 _x20 h0 h4 h5 h7 h9
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 5 6 := fun t => c393 h h18 h10 h1 h12 t h3
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  have h21 : ¬ p false 0 2 := fun t => c12025 h t h20 h17 h16 h13 _x1 _x20 h0 _x7 h2 h3 h4 h5 h6
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c2 h h21 t)
  have h23 : ¬ p true 2 3 := fun t => c85 h h18 h22 t _x29 h14 h3
  have h24 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h23)
  have h25 : ¬ p false 4 5 := fun t => c674 h h7 h2 h24 h0 t _x20
  exact c7504 h _x1 _x20 h24 h2 h13 h9 h0 h25 h20 h5 h7
theorem c12027 (_x10 : p false 1 5) (_x37 : p true 3 4) (_x25 : p true 0 4) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h3 : ¬ p false 1 6 := fun t => c300 h h0 _x1 t _x15 h1 h2
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 3 6 := fun t => c288 h h0 _x1 _x10 h1 _x15 t
  have h10 : ¬ p false 2 3 := fun t => c290 h h8 _x1 _x10 h2 t _x15
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h13 : ¬ p true 5 6 := fun t => c761 h _x29 h5 h7 h6 t h11
  have h14 : ¬ p true 2 5 := fun t => c771 h h4 h5 t h6 _x37 h11
  have h15 : ¬ p true 1 5 := fun t => c859 h h4 t h6 h7 h12 h11
  have h16 : ¬ p true 3 5 := fun t => c759 h h4 h5 h7 h6 t h11
  have h17 : ¬ p true 0 2 := fun t => c199 h _x25 t h5 h4 h11 _x37
  have h18 : ¬ p true 0 3 := fun t => c247 h _x25 t h11 h4 h5 h7
  have h19 : ¬ p true 0 1 := fun t => c183 h _x25 t h4 h11 h12 h7
  exact c3178 h h17 h19 h18 h13 h12 h16 h4 h15 h7 h14 _x29
theorem c12028 (_x15 : p false 2 6) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c12026 h t _x20 _x7 _x27 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 _x27 _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h5 : ¬ p false 2 4 := fun t => c11192 h t _x27 _x29
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c300 h h2 h0 t _x15 h1 h4
  have h10 : ¬ p false 0 4 := fun t => c692 h t h2 h4 h1 _x15 _x20
  have h11 : ¬ p false 3 4 := fun t => c688 h h8 h2 t _x20 _x15 h1
  have h12 : ¬ p false 1 3 := fun t => c278 h h6 h0 t h4 h1 _x15
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h15 : ¬ p false 1 5 := fun t => c12027 h t h14 h13 _x15 h0 _x7 _x27 _x29
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1266 h _x7 h12 h15 h9 h10 h5 h11 t)
  have h18 : ¬ p false 2 3 := fun t => c678 h h8 h2 t _x15 _x20 h17
  have h19 : ¬ p false 0 2 := fun t => c664 h h2 t _x15 _x20 h17 h4
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  exact c85 h h13 h21 h20 _x29 h16 h3
theorem c12029 (_x4 : p false 0 4) (_x10 : p false 1 5) (_x20 : p false 4 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p false 2 6 := fun t => c12028 h t _x20 _x7 _x27 _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c11779 h t _x27 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c12026 h t _x20 _x7 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11418 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 3 4 := fun t => c526 h h6 h4 _x10 h5 t _x20
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c789 h _x29 h0 h2 t h3 h8
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c11997 h t _x20 h4 h0 _x27 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c12010 h t _x7 _x27 _x29)
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c11931 h t _x27 _x29)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h16 : ¬ p true 2 5 := fun t => c11973 h _x20 _x10 _x4 h4 t _x27 _x29
  have h17 : ¬ p false 3 6 := fun t => c528 h _x4 h4 _x10 h5 t _x20
  have h18 : ¬ p false 1 6 := fun t => c572 h _x4 h14 h5 _x10 t _x20
  have h19 : ¬ p false 2 3 := fun t => c676 h _x4 h14 t h13 h10 _x20
  have h20 : p true 3 6 := Classical.byContradiction (fun t => c18 h h17 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h23 : ¬ p true 3 5 := fun t => c759 h h21 h0 h15 h3 t h20
  have h24 : ¬ p true 1 5 := fun t => c819 h t _x29 h20 h2 h15 h3
  exact c3783 h h24 h23 h0 h8 h15 h2 h12 h20 h22 h21 h9 h16
theorem c12031 (_x36 : p true 2 6) (_x4 : ¬ p false 0 4) (_x38 : p true 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : ¬ p true 3 6 := fun t => c529 h h3 h0 h2 _x38 t h1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 4 := fun t => c783 h h2 h6 _x36 h1 t _x38
  have h8 : ¬ p true 0 5 := fun t => c489 h t h3 h1 _x36 h6 h2
  have h9 : ¬ p true 2 5 := fun t => c409 h h3 h0 h2 t _x36 h1
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h13 : ¬ p false 2 4 := fun t => c732 h _x6 h11 h12 t h10 h5
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c63 h h3 h0 h2 _x38 t h14
  have h16 : ¬ p true 0 3 := fun t => c127 h h3 t _x38 h2 h6 h14
  have h17 : ¬ p true 5 6 := fun t => c415 h h3 h0 h2 t _x36 h14
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c1693 h h16 h15 h7 h4 h8 h9 t h17)
  have h20 : ¬ p false 1 6 := fun t => c376 h _x6 h11 h12 h18 _x8 t
  have h21 : ¬ p true 0 2 := fun t => c413 h t h0 h2 h19 h1 _x36
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 h20 _x4 h13 t _x20)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  exact c650 h _x6 h23 h12 h22 h10 h5
theorem c12032 (_x16 : p false 3 4) (_x3 : p false 0 3) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 4 5 := fun t => c686 h _x6 _x3 _x16 t _x14 _x15
  have h1 : ¬ p false 2 4 := fun t => c732 h _x6 _x5 _x14 t _x16 _x18
  exact c1274 h _x1 _x7 _x10 _x11 _x4 h1 h0 _x20
theorem c12033 (_x5 : p false 0 5) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x38 : p true 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c12031 h t _x4 _x38 _x10 _x1 _x20 _x7 _x8 _x6
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h6 : ¬ p true 3 6 := fun t => c529 h h5 h2 h4 _x38 t h3
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h8 : ¬ p false 1 6 := fun t => c376 h _x6 _x5 _x14 _x12 _x8 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c573 h h5 t _x38 h4 h9 h3
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c12032 h t h11 h8 _x5 _x14 h1 h7 _x4 _x10 _x1 _x20 _x7 _x6
  have h13 : p false 2 4 := Classical.byContradiction (fun t => c1275 h _x1 _x7 _x10 h8 _x4 t h12 _x20)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c1273 h _x1 _x7 _x10 h8 _x4 h12 t _x20)
  exact c738 h _x6 _x5 h14 h13 _x12 h7
theorem c12034 (_x11 : ¬ p false 1 6) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : ¬ p true 2 6 := fun t => c12031 h t _x4 h0 _x10 _x1 _x20 _x7 _x8 _x6
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p true 0 3 := fun t => c573 h h3 t h0 h4 h6 h5
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : ¬ p false 4 5 := fun t => c686 h _x6 h8 _x16 t _x14 h2
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 _x11 _x4 t h9 _x20)
  have h11 : ¬ p false 1 4 := fun t => c230 h _x6 h8 _x8 t h10 h2
  have h12 : ¬ p false 5 6 := fun t => c682 h _x6 h8 _x16 h10 _x14 t
  exact c5329 h _x17 h8 _x11 _x1 _x16 _x5 h2 h11 _x6 h12 _x7
theorem c12035 (_x2 : p false 0 2) (_x3 : p false 0 3) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x20 : ¬ p false 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 4 := fun t => c214 h _x6 _x2 t _x16 _x8 _x11
  have h1 : ¬ p false 5 6 := fun t => c336 h _x3 _x2 _x14 t _x11 _x8
  have h2 : ¬ p false 1 4 := fun t => c206 h _x6 _x2 _x12 _x16 t _x11
  exact c1779 h _x4 h2 h0 _x20 _x5 _x10 _x17 h1
theorem c12036 (_x3 : p false 0 3) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h4 : ¬ p false 4 5 := fun t => c806 h _x11 h2 _x16 t _x14 h3
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h4 t)
  have h6 : ¬ p true 2 3 := fun t => c25 h h1 _x22 _x28 t h0 h5
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 0 2 := fun t => c12035 h t _x3 _x11 _x16 _x5 _x12 _x14 _x4 _x17 _x10 _x20 h2 h10
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c437 h h1 h12 _x28 h8 t h9
  have h14 : ¬ p true 3 4 := fun t => c79 h h1 h12 _x28 h8 h0 t
  have h15 : ¬ p true 1 6 := fun t => c439 h h7 h12 _x28 t h9 h5
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c1760 h t _x29 h6 h14 _x27 h15 _x36 h13)
  have h18 : ¬ p false 2 4 := fun t => c682 h h10 _x3 _x16 t _x14 h16
  have h19 : ¬ p true 2 4 := fun t => c29 h h17 _x22 _x28 t h5 h0
  exact c13 h h18 h19
theorem c12037 (_x16 : p false 3 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 0 5 := fun t => c12033 h t _x12 _x14 _x4 h2 _x10 _x1 _x20 _x7 h1 h0
  have h4 : ¬ p true 2 6 := fun t => c12031 h t _x4 h2 _x10 _x1 _x20 _x7 h1 h0
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c12034 h t _x16 h3 _x14 _x4 _x17 _x10 _x1 _x20 _x7 h1 h0)
  have h9 : ¬ p false 4 5 := fun t => c806 h h8 h1 _x16 t _x14 h5
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h11 : ¬ p false 0 3 := fun t => c12036 h t h8 _x16 h3 _x12 _x14 h4 _x4 _x17 _x10 h6 _x20 h7 _x29 _x27
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 4 := fun t => c29 h h12 h6 h7 t h10 h2
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 0 2 := fun t => c214 h h0 t h14 _x16 h1 h8
  have h16 : ¬ p false 5 6 := fun t => c802 h h8 h1 _x16 h14 _x14 t
  exact c1083 h _x1 h15 h11 _x4 _x10 _x17 h9 h16
theorem c12038 (_x12 : p false 2 3) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 3 6 := fun t => c529 h h4 h1 h3 h0 t h2
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 0 5 := fun t => c12033 h t _x12 _x14 _x4 h0 _x10 _x1 _x20 _x7 h8 h9
  have h11 : p true 0 5 := Classical.byContradiction (fun t => c5 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c12037 h t _x12 _x14 _x4 _x17 _x10 _x1 _x20 _x7 _x29 _x27
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 2 3 := fun t => c141 h h11 h4 h13 t h7 h3
  have h15 : ¬ p true 2 5 := fun t => c31 h h4 h1 h7 t h0 h13
  have h16 : ¬ p true 0 2 := fun t => c79 h h4 t h7 h3 h0 h13
  have h17 : ¬ p true 1 6 := fun t => c543 h h11 h1 t h2 h13 h0
  have h18 : ¬ p true 2 4 := fun t => c27 h h11 h1 h7 t h13 h0
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c1595 h h16 h14 h18 h15 _x27 h17 h5 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h23 : ¬ p true 0 3 := fun t => c537 h t h1 h3 h20 h2 h13
  have h24 : ¬ p false 1 4 := fun t => c210 h h9 h19 h22 t h8 h6
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c1774 h _x4 h24 h12 _x20 h10 _x10 _x17 t)
  exact c336 h h25 h19 _x14 h26 h21 h8
theorem c12039 (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 2 6 := fun t => c12031 h t _x4 h2 _x10 _x1 _x20 _x7 h1 h0
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h9 : ¬ p true 3 6 := fun t => c529 h h8 h5 h7 h2 t h6
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p false 2 3 := fun t => c12038 h t _x14 _x4 _x17 _x10 _x1 _x20 _x7 _x29 _x27
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c25 h h8 h5 h11 h13 h2 t
  have h15 : ¬ p true 2 4 := fun t => c63 h h8 h5 h7 h2 h13 t
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h15)
  have h18 : ¬ p false 1 4 := fun t => c820 h t h1 h10 h4 _x14 h16
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 0 5 := fun t => c131 h t h8 h19 h11 h13 h2
  have h21 : ¬ p true 0 2 := fun t => c89 h h8 t h13 h2 h7 h19
  have h22 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h23 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h21)
  have h24 : ¬ p false 3 4 := fun t => c658 h h22 h23 h4 h10 t h16
  have h25 : ¬ p false 0 3 := fun t => c698 h h22 t h10 h4 h17 h16
  exact c1236 h _x1 _x7 h18 _x10 h25 h12 h24 _x17
theorem c12040 (_x11 : ¬ p false 1 6) (_x19 : ¬ p false 4 5) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x16 : p false 3 4) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x38 : p true 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 _x11 _x4 t _x19 _x20)
  have h5 : ¬ p true 0 3 := fun t => c573 h h0 t _x38 h1 h3 h2
  have h6 : ¬ p false 0 3 := fun t => c684 h _x5 t _x16 h4 _x15 _x21
  exact c3 h h6 h5
theorem c12041 (_x5 : p false 0 5) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 5 := fun t => c12039 h t _x4 _x17 _x10 _x1 _x20 _x7 _x29 _x27
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c389 h h0 h1 h3 h5 t h2
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 3 4 := fun t => c31 h h0 h1 h3 h5 h8 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h13 : ¬ p true 2 6 := fun t => c12031 h t _x4 h8 _x10 _x1 _x20 _x7 h12 h11
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c740 h h11 _x5 t h10 _x12 h14
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c25 h h0 h1 h3 t h8 h16
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c12040 h t h15 _x5 h7 h10 h14 _x4 h8 _x10 _x1 _x20 _x7)
  have h19 : ¬ p false 0 2 := fun t => c324 h _x5 t _x12 h12 h18 h7
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c1086 h _x1 h19 t _x4 _x10 h4 _x17 h15)
  have h22 : ¬ p true 1 6 := fun t => c425 h h20 h1 t h2 h16 h5
  have h23 : ¬ p false 2 4 := fun t => c684 h _x5 h21 h10 t h14 h7
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c1760 h t _x29 h17 h9 _x27 h22 h13 h6)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  exact c29 h h24 h1 h3 h25 h16 h8
theorem c12042 (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x12 : p false 2 3) (_x21 : p false 5 6) (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 3 4 := fun t => c31 h h0 h1 _x28 h3 h2 t
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h8 : ¬ p true 2 4 := fun t => c127 h h0 h7 h2 h6 _x28 t
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h8)
  have h10 : ¬ p false 0 2 := fun t => c214 h _x6 t h9 h5 _x8 _x11
  have h11 : ¬ p false 4 5 := fun t => c790 h _x11 _x8 _x12 h9 t _x21
  exact c1086 h _x1 h10 _x3 _x4 _x10 _x14 _x17 h11
theorem c12043 (_x13 : p false 2 4) (_x3 : p false 0 3) (_x32 : ¬ p true 1 6) (_x12 : p false 2 3) (_x42 : ¬ p true 5 6) (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 3 4 := fun t => c31 h _x25 _x22 _x28 _x35 _x38 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 0 2 := fun t => c214 h h6 t _x13 h3 h5 h0
  have h8 : ¬ p false 1 4 := fun t => c230 h h6 _x3 h5 t _x13 h4
  have h9 : ¬ p false 4 5 := fun t => c790 h h0 h5 _x12 _x13 t h1
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h9 t)
  have h13 : ¬ p true 2 3 := fun t => c57 h h10 _x22 h11 h12 _x38 t
  have h14 : ¬ p true 0 3 := fun t => c129 h _x25 t _x38 _x35 _x28 h11
  exact c1760 h h14 _x29 h13 h2 _x27 _x32 _x36 _x42
theorem c12044 (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p false 2 5 := fun t => c12039 h t _x4 _x17 _x10 _x1 _x20 _x7 _x29 _x27
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c389 h h0 h1 h3 h5 t h2
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : ¬ p true 3 4 := fun t => c31 h h0 h1 h3 h5 h8 t
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h12 : ¬ p true 2 6 := fun t => c12031 h t _x4 h8 _x10 _x1 _x20 _x7 h11 h10
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : ¬ p false 0 5 := fun t => c12041 h t _x12 _x4 _x17 _x10 _x1 _x20 _x7 _x29 _x27
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c5 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c487 h h15 h0 h2 t h3 h5
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c12042 h t h17 _x12 h7 h4 _x4 _x17 _x10 _x1 h3 h11 h10)
  have h19 : ¬ p false 2 4 := fun t => c12043 h t h18 h16 _x12 h6 h5 h12 h0 h8 h1 h3 _x29 _x27
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c63 h h0 h1 h13 h8 t h20
  have h22 : ¬ p true 0 3 := fun t => c127 h h0 t h8 h13 h3 h20
  exact c1760 h h22 _x29 h21 h9 _x27 h16 h12 h6
theorem c12045 (_x4 : ¬ p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h8 : ¬ p true 3 6 := fun t => c529 h h7 h2 h1 h0 t h3
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h8)
  have h10 : ¬ p true 2 6 := fun t => c12031 h t _x4 h0 _x10 _x1 _x20 _x7 h5 h6
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c12039 h t _x4 _x17 _x10 _x1 _x20 _x7 _x29 _x27
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c31 h h7 h2 h4 h13 h0 t
  have h15 : ¬ p true 5 6 := fun t => c389 h h7 h2 h4 h13 t h3
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h17 : ¬ p false 2 3 := fun t => c12044 h t _x4 _x17 _x10 _x1 _x20 _x7 _x29 _x27
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h19 : ¬ p true 4 5 := fun t => c25 h h7 h2 h4 h18 h0 t
  have h20 : ¬ p true 2 4 := fun t => c63 h h7 h2 h1 h0 h18 t
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h19)
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c1838 h t h20 h14 h19 _x27 h10 h8 h15)
  have h23 : ¬ p true 0 5 := fun t => c131 h t h7 h22 h4 h18 h0
  have h24 : ¬ p true 0 2 := fun t => c89 h h7 t h18 h0 h1 h22
  have h25 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h23)
  have h26 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h24)
  exact c658 h h25 h26 h11 h9 h16 h21
theorem c12046 (_x11 : p false 1 6) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 1 4 := fun t => c252 h h1 _x4 t h0 _x12 _x15
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c403 h _x26 _x22 h3 _x41 t _x35
  have h5 : ¬ p false 2 4 := fun t => c256 h h1 _x4 t _x12 h0 _x11
  have h6 : ¬ p false 0 2 := fun t => c218 h _x4 t _x15 _x11 h0 _x16
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : ¬ p true 5 6 := fun t => c385 h _x26 _x22 _x28 h7 _x41 t
  have h10 : ¬ p true 1 6 := fun t => c423 h _x26 _x22 t _x41 h7 _x35
  have h11 : ¬ p true 3 4 := fun t => c27 h _x26 _x22 _x28 h7 t _x38
  have h12 : ¬ p true 2 3 := fun t => c47 h _x26 _x22 h3 h7 t _x38
  have h13 : ¬ p true 0 3 := fun t => c93 h t h8 h7 h3 _x31 _x38
  exact c1760 h h13 _x29 h12 h11 _x27 h10 h4 h9
theorem c12047 (_x15 : p false 2 6) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 1 4 := fun t => c252 h h6 _x4 t h5 _x12 _x15
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c403 h h0 h3 h8 _x41 t h1
  have h10 : ¬ p true 3 6 := fun t => c769 h h8 h4 h1 h2 t _x41
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c12046 h t _x15 _x16 h0 h1 _x12 _x4 h2 _x31 h3 _x41 h4 _x29 _x27
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c7855 h h12 t _x5 _x15 _x14 _x1 _x4 _x16 h6 h7 _x17)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c1326 h _x1 _x7 h7 h12 _x5 _x14 _x17 t)
  have h16 : ¬ p true 0 4 := fun t => c487 h h0 t _x41 h13 h4 h1
  have h17 : ¬ p true 2 4 := fun t => c423 h h0 h3 h13 _x41 t h1
  have h18 : ¬ p false 0 3 := fun t => c680 h _x4 t _x12 _x15 h14 h15
  have h19 : ¬ p false 0 2 := fun t => c632 h _x4 t _x12 h11 h14 h15
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h21 : p true 0 2 := Classical.byContradiction (fun t => c2 h h19 t)
  have h22 : ¬ p true 4 5 := fun t => c545 h h20 h3 h13 _x41 t h2
  have h23 : ¬ p true 5 6 := fun t => c525 h h20 h3 h8 _x41 t h2
  exact c9288 h h17 h16 h23 h9 _x27 h10 h21 h2 h1 h3 h22
theorem c12048 (_x36 : p true 2 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 3 6 := fun t => c271 h _x26 _x22 _x28 _x36 t _x38
  have h3 : ¬ p true 3 4 := fun t => c783 h _x31 _x28 _x36 _x41 t _x38
  have h4 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 _x36 _x28 _x31
  have h5 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 _x28 _x36 _x41 t
  have h6 : ¬ p true 1 4 := fun t => c403 h _x26 _x22 t _x41 _x36 _x35
  have h7 : ¬ p true 2 4 := fun t => c8228 h t _x27 h6 h2 h5 _x22 h3 _x28 _x35 h4 _x41 _x26
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c256 h h1 _x4 h8 _x12 h0 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 0 3 := fun t => c301 h t _x22 h10 _x36 _x35 _x38
  have h12 : ¬ p true 2 3 := fun t => c299 h _x26 _x22 h10 _x36 t _x38
  exact c1656 h h11 _x29 h12 h2 h4 h6 h7 h5
theorem c12049 (_x5 : ¬ p false 0 5) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c12045 h t _x17 _x10 _x1 _x20 _x7 _x29 _x27)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h10 : ¬ p true 2 6 := fun t => c12048 h t h9 h0 _x12 h1 h2 h3 h4 h5 h6 _x29 _x27
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c252 h h8 h1 t h7 _x12 h11
  have h13 : ¬ p false 3 4 := fun t => c12047 h h11 t _x5 _x14 _x12 h1 _x17 h3 _x1 h5 _x7 _x29 _x27
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c1766 h h12 t h13 _x20 _x5 _x10 _x14 _x17)
  have h16 : ¬ p true 1 6 := fun t => c543 h h9 h4 t h5 h14 h2
  have h17 : ¬ p false 1 6 := fun t => c256 h h8 h1 h15 _x12 h7 t
  exact c11 h h17 h16
theorem c12050 (_x15 : p false 2 6) (_x16 : p false 3 4) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 1 4 := fun t => c252 h _x6 _x4 t _x8 _x12 _x15
  have h3 : ¬ p false 4 5 := fun t => c740 h _x6 _x5 t _x16 _x12 _x15
  have h4 : ¬ p false 5 6 := fun t => c716 h _x5 _x4 _x16 _x12 _x15 t
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c1322 h _x1 _x7 h2 t _x14 _x17 h3 h4)
  have h8 : ¬ p true 0 2 := fun t => c405 h t h1 h5 _x41 h6 h0
  have h9 : ¬ p false 0 2 := fun t => c218 h _x4 t _x15 h7 _x8 _x16
  exact c2 h h9 h8
theorem c12051 (_x11 : p false 1 6) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x15 : ¬ p false 2 6) (_x16 : p false 3 4) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h4 : ¬ p true 3 4 := fun t => c783 h h1 h2 h3 _x41 t h0
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 4 5 := fun t => c620 h h6 _x5 t _x16 h5 _x11
  have h8 : ¬ p false 2 4 := fun t => c256 h h6 _x4 t _x12 h5 _x11
  have h9 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 _x16 h5 _x11 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c1522 h t _x7 h8 _x15 _x10 _x17 h7 h9)
  have h13 : ¬ p true 0 2 := fun t => c413 h t _x22 h1 h10 _x41 h3
  have h14 : ¬ p true 3 6 := fun t => c763 h h1 h2 h11 _x41 t h0
  have h15 : ¬ p false 1 4 := fun t => c206 h h6 h12 _x12 _x16 t _x11
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c990 h h13 _x25 _x26 _x27 _x29 t h4 h14)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  exact c847 h h1 h17 _x41 h3 h16 h0
theorem c12052 (_x23 : p true 0 2) (_x13 : p false 2 4) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x5 : p false 0 5) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c413 h _x23 _x22 _x31 t _x41 _x36
  have h1 : ¬ p true 3 6 := fun t => c305 h _x23 _x22 _x32 t _x38 _x35
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c738 h _x6 _x5 h2 _x13 _x12 h3
theorem c12053 (_x19 : ¬ p false 4 5) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p true 0 2 := fun t => c12052 h t _x13 h6 h5 _x5 h4 _x12 h3 h2 h1 h0 _x6
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c1862 h _x10 _x14 _x17 _x19 _x11 _x15 t _x20)
  have h10 : ¬ p false 5 6 := fun t => c708 h _x5 _x4 _x13 _x12 h9 t
  have h11 : ¬ p false 1 4 := fun t => c210 h _x6 h8 _x13 t _x8 h9
  exact c1322 h _x1 _x7 h11 _x11 _x14 _x17 _x19 h10
theorem c12054 (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p true 0 3 := fun t => c301 h t h2 h4 h1 h0 h3
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h9 : ¬ p true 0 2 := fun t => c12052 h t _x13 h4 h1 _x5 h0 _x12 h3 h7 h2 h8 _x6
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c12053 h t _x13 _x11 _x15 _x5 _x14 _x12 _x4 _x17 _x10 _x1 _x20 _x7 _x8 _x6)
  have h12 : ¬ p false 3 6 := fun t => c738 h _x6 _x5 h11 _x13 _x12 t
  have h13 : ¬ p false 5 6 := fun t => c670 h _x6 h6 _x12 _x13 h11 t
  have h14 : ¬ p false 1 4 := fun t => c82 h _x5 h10 _x12 _x8 t h11
  exact c1372 h _x1 _x7 h14 _x10 _x15 h12 _x20 h13
theorem c12055 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c12049 h t _x14 _x12 _x17 _x10 _x1 _x20 _x7 _x29 _x27)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c12045 h t _x17 _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 2 6 := fun t => c12050 h t _x16 h0 _x14 _x12 h2 _x17 _x1 h6 _x7 h8 h9
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c783 h h4 h7 h11 h6 t h3
  have h13 : ¬ p true 0 4 := fun t => c409 h t h5 h4 h1 h11 h6
  have h14 : ¬ p true 0 5 := fun t => c12048 h h11 t h1 _x12 h2 h3 h4 h5 h6 h7 _x29 _x27
  have h15 : ¬ p false 1 6 := fun t => c12051 h t h14 h13 h10 _x16 h0 _x12 h2 _x17 _x10 h5 h6 _x7 _x29 _x27
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p false 2 4 := fun t => c12054 h t h15 h10 h0 _x14 _x12 h2 _x17 _x10 _x1 _x20 _x7 h8 h9
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 3 6 := fun t => c763 h h4 h7 h18 h6 t h3
  have h20 : ¬ p true 2 3 := fun t => c855 h h16 h4 h3 t h18 h6
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c990 h t h13 h14 _x27 _x29 h20 h12 h19)
  have h23 : ¬ p true 4 5 := fun t => c413 h h22 h5 h4 t h6 h11
  have h24 : ¬ p true 5 6 := fun t => c417 h h22 h5 h4 t h6 h18
  have h25 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h23)
  have h26 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h24)
  have h27 : ¬ p false 1 4 := fun t => c618 h h9 h0 h25 t h8 h21
  have h28 : p false 0 2 := Classical.byContradiction (fun t => c11479 h h15 _x10 _x1 _x16 _x14 h27 t h25 h17 h9 h0)
  exact c632 h h2 h28 _x12 h21 h26 h25
theorem c12056 (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12045 h t _x17 _x10 _x1 _x20 _x7 _x29 _x27)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c12049 h t _x14 _x12 _x17 _x10 _x1 _x20 _x7 _x29 _x27)
  have h10 : ¬ p false 3 4 := fun t => c12055 h t _x14 _x12 _x17 _x10 _x1 _x20 _x7 _x29 _x27
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c783 h h2 h5 t h4 h11 h1
  have h13 : ¬ p true 1 6 := fun t => c767 h t h5 h8 h1 h11 h4
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p false 1 4 := fun t => c252 h h7 h0 t h6 _x12 h14
  have h17 : ¬ p false 2 4 := fun t => c256 h h7 h0 t _x12 h6 h15
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c1762 h h16 h17 h10 _x20 _x10 _x14 _x17 t)
  have h20 : ¬ p true 0 2 := fun t => c53 h t h3 h18 h11 h1 h8
  have h21 : ¬ p false 0 2 := fun t => c324 h h9 t _x12 h6 h15 h19
  exact c2 h h21 h20
theorem c12057 (_x15 : p false 2 6) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h4 : ¬ p true 2 4 := fun t => c385 h h0 h1 h2 t _x41 h3
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h4)
  have h6 : ¬ p false 1 6 := fun t => c256 h _x6 _x4 h5 _x12 _x8 t
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 1 4 := fun t => c252 h _x6 _x4 t _x8 _x12 _x15
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 0 3 := fun t => c5329 h _x17 t h6 _x1 _x16 _x5 _x15 h8 _x6 _x21 _x7
  have h11 : ¬ p true 0 3 := fun t => c525 h t h1 h9 _x41 h3 h7
  exact c3 h h10 h11
theorem c12058 (_x36 : p true 2 6) (_x26 : p true 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 _x28 _x36 _x41 t
  have h1 : ¬ p true 3 6 := fun t => c271 h _x26 _x22 _x28 _x36 t _x38
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c722 h _x6 _x4 h2 _x14 _x12 h3
theorem c12059 (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p true 2 6 := fun t => c12058 h t h3 _x14 _x12 _x4 h2 h1 _x41 h0 _x6
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 5 6 := fun t => c714 h _x6 _x4 _x16 _x12 _x14 t
  exact c12057 h h5 h6 _x16 _x5 _x12 _x4 _x17 _x1 _x41 _x7 _x8 _x6
theorem c12060 (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h4 : ¬ p false 3 4 := fun t => c12059 h t _x5 _x14 _x12 _x4 _x17 _x1 _x41 _x7 _x8 _x6
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p true 1 6 := fun t => c543 h h3 h1 t _x41 h5 h0
  have h7 : ¬ p true 2 4 := fun t => c27 h h3 h1 h2 t h5 h0
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h7)
  exact c256 h _x6 _x4 h9 _x12 _x8 h8
theorem c12061 (_x15 : p false 2 6) (_x24 : ¬ p true 0 3) (_x16 : p false 3 4) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x38 : p true 3 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p false 5 6 := fun t => c714 h h0 _x4 _x16 _x12 _x14 t
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : ¬ p true 2 3 := fun t => c749 h _x30 _x28 t _x38 h2 _x41
  have h4 : ¬ p false 3 6 := fun t => c720 h _x5 _x4 _x16 t _x15 _x14
  have h5 : ¬ p false 4 5 := fun t => c740 h h0 _x5 t _x16 _x12 _x15
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : ¬ p true 2 4 := fun t => c759 h _x32 _x28 t h7 _x38 h6
  have h9 : ¬ p true 2 6 := fun t => c781 h _x30 _x28 t h6 _x38 h7
  have h10 : ¬ p true 2 5 := fun t => c769 h _x30 _x28 t _x38 h6 _x41
  exact c3246 h _x27 _x24 h3 _x38 _x32 h6 h8 _x30 h7 h9 _x41 h10
theorem c12062 (_x16 : p false 3 4) (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12045 h t _x17 _x10 _x1 _x20 _x7 _x29 _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c12056 h t _x12 _x17 _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c12060 h t h2 _x12 h0 _x17 _x1 h4 _x7 h1 h3)
  have h6 : ¬ p false 1 4 := fun t => c132 h h5 h0 t h1 _x12 h2
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p false 1 6 := fun t => c376 h h3 h5 h2 _x12 h1 t
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : ¬ p false 5 6 := fun t => c714 h h3 h0 _x16 _x12 h2 t
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 0 3 := fun t => c525 h t h12 h7 h4 h15 h10
  have h17 : ¬ p true 2 3 := fun t => c749 h h7 h13 t h10 h15 h4
  have h18 : ¬ p false 2 6 := fun t => c12061 h t h16 _x16 h7 h9 h5 h2 _x12 h0 h10 h4 h13 _x27
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c1372 h _x1 _x7 h6 _x10 h18 t _x20 h14)
  have h21 : ¬ p true 3 4 := fun t => c783 h h11 h13 h19 h4 t h10
  have h22 : ¬ p false 4 5 := fun t => c722 h h3 h0 t h2 _x12 h20
  have h23 : ¬ p false 2 4 := fun t => c732 h h3 h5 h2 t _x16 h20
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h25 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h26 : ¬ p true 3 6 := fun t => c781 h h7 h13 h19 t h10 h24
  exact c3887 h h19 h21 h13 _x29 h25 h11 h24 h26 h17 h7 h9 h15
theorem c12063 (_x21 : p false 5 6) (_x13 : p false 2 4) (_x16 : ¬ p false 3 4) (_x30 : p true 1 4) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : ¬ p true 2 6 := fun t => c783 h h1 h2 t _x41 h3 h0
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h7 : ¬ p true 2 5 := fun t => c767 h h6 h2 t h0 h3 _x41
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p false 3 6 := fun t => c708 h _x5 _x4 _x13 _x12 t _x21
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c1223 h _x1 _x7 _x10 _x11 t _x16 _x17 h9)
  have h12 : ¬ p true 2 4 := fun t => c763 h h1 h2 t _x41 h10 h0
  have h13 : ¬ p false 4 5 := fun t => c680 h _x4 h11 _x12 h5 _x21 t
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c747 h h6 h2 t h0 h14 _x41
  have h16 : ¬ p true 0 3 := fun t => c545 h t h8 h6 _x41 h14 h0
  exact c3246 h _x27 h16 h15 h0 h6 h10 h12 _x30 h14 h4 _x41 h7
theorem c12064 (_x42 : p true 5 6) (_x37 : p true 3 4) (_x30 : p true 1 4) (_x32 : p true 1 6) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 5 := fun t => c543 h t _x22 _x32 _x41 _x37 _x38
  have h1 : ¬ p true 2 3 := fun t => c749 h _x30 _x28 t _x38 _x42 _x41
  have h2 : ¬ p true 0 4 := fun t => c547 h t _x22 _x32 _x42 _x38 _x37
  have h3 : ¬ p true 2 4 := fun t => c755 h _x32 _x28 t _x37 _x38 _x42
  exact c10676 h _x37 h1 _x31 _x28 h2 _x42 _x41 _x32 _x22 _x38 h3 _x27 h0
theorem c12065 (_x12 : p false 2 3) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c12045 h t _x17 _x10 _x1 _x20 _x7 _x29 _x27)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c12056 h t _x12 _x17 _x10 _x1 _x20 _x7 _x29 _x27)
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c12060 h t h8 _x12 h0 _x17 _x1 h4 _x7 h6 h7)
  have h10 : ¬ p false 1 6 := fun t => c376 h h7 h9 h8 _x12 h6 t
  have h11 : ¬ p false 1 4 := fun t => c132 h h9 h0 t h6 _x12 h8
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h14 : ¬ p false 3 4 := fun t => c12062 h t _x12 _x17 _x10 _x1 _x20 _x7 _x29 _x27
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 5 6 := fun t => c12064 h t h15 h13 h12 h1 h2 h3 h4 h5 _x27
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c12063 h h17 t h14 h13 h10 h9 _x12 h0 _x17 _x10 _x1 h4 _x7 _x27
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c1272 h _x1 _x7 _x10 h10 h18 h14 t _x20)
  have h21 : ¬ p true 3 6 := fun t => c763 h h2 h5 h19 h4 t h1
  have h22 : ¬ p false 3 6 := fun t => c722 h h7 h0 h20 h8 _x12 t
  exact c18 h h22 h21
theorem c12066 (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : ¬ p true 2 4 := fun t => c47 h _x26 _x22 _x30 t _x33 _x38
  have h1 : ¬ p true 0 4 := fun t => c131 h _x26 t _x30 _x28 _x33 _x38
  have h2 : ¬ p true 5 6 := fun t => c749 h _x30 _x28 _x33 _x38 t _x41
  have h3 : ¬ p true 3 4 := fun t => c51 h _x26 _x22 _x30 t _x33 _x35
  have h4 : ¬ p true 3 6 := fun t => c769 h _x30 _x28 _x35 _x38 t _x41
  have h5 : ¬ p true 4 5 := fun t => c57 h _x23 _x22 _x30 t _x38 _x33
  exact c1842 h h1 h0 h3 h5 _x32 _x36 h4 h2
theorem c12067 (_x40 : p true 4 5) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c23 h _x26 _x22 _x28 _x33 t _x40
  have h1 : ¬ p true 3 6 := fun t => c751 h _x31 _x28 _x33 t _x41 _x40
  have h2 : ¬ p true 0 4 := fun t => c25 h t _x22 _x28 _x33 _x38 _x40
  exact c1861 h h2 _x30 _x34 h0 _x27 _x32 _x36 h1
theorem c12068 (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c1840 h _x30 _x34 _x37 _x40 _x27 _x32 _x36 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c1841 h _x30 _x34 _x37 _x40 _x27 _x32 _x36 t)
  exact c269 h _x24 _x22 _x28 _x35 h0 h1
theorem c12069 (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 4 5 := fun t => c12067 h t _x34 _x30 _x36 _x32 _x26 _x33 _x38 _x31 _x22 _x41 _x28 _x27
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c12068 h t h0 _x34 _x30 _x36 _x32 _x24 _x35 _x22 _x28 _x27)
  have h2 : ¬ p true 0 4 := fun t => c59 h t _x22 _x31 _x35 _x33 h1
  have h3 : ¬ p true 5 6 := fun t => c745 h _x31 _x28 _x33 h1 _x41 t
  exact c1855 h h2 _x30 _x34 h0 _x27 _x32 _x36 h3
theorem c12070 (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c12069 h t _x30 _x36 _x32 _x24 _x26 _x35 _x33 _x38 _x31 _x22 _x41 _x28 _x27)
  have h1 : ¬ p true 3 6 := fun t => c763 h _x31 _x28 h0 _x41 t _x38
  have h2 : ¬ p true 3 4 := fun t => c27 h _x26 _x22 _x28 h0 t _x38
  have h3 : ¬ p true 5 6 := fun t => c385 h _x26 _x22 _x28 h0 _x41 t
  exact c5194 h h0 _x22 _x36 h1 _x31 _x32 _x24 h3 h2 _x30 _x28 _x38
theorem c12071 (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 1 4 := fun t => c12066 h t _x36 _x32 _x23 _x26 _x35 _x33 _x38 _x22 _x41 _x28
  exact c12070 h h0 _x36 _x27 _x32 _x24 _x26 _x35 _x33 _x38 _x31 _x22 _x41 _x28
theorem c12072 (_x32 : ¬ p true 1 6) (_x24 : p true 0 3) (_x27 : ¬ p true 0 6) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c12071 h t _x32 _x24 _x23 _x26 _x35 _x33 _x38 _x31 _x22 _x41 _x28 _x27)
  have h1 : ¬ p true 3 4 := fun t => c783 h _x31 _x28 h0 _x41 t _x38
  have h2 : ¬ p true 5 6 := fun t => c273 h _x24 _x22 _x28 h0 t _x38
  have h3 : ¬ p true 1 4 := fun t => c847 h _x31 t _x41 h0 _x33 _x38
  have h4 : ¬ p true 0 4 := fun t => c727 h _x26 t _x41 h0 _x33 _x38
  have h5 : ¬ p true 4 5 := fun t => c391 h _x26 _x22 _x28 h0 _x41 t
  have h6 : ¬ p true 3 6 := fun t => c271 h _x26 _x22 _x28 h0 t _x38
  exact c1849 h h4 h3 h1 h5 _x27 _x32 h6 h2
theorem c12073 (_x32 : p true 1 6) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c855 h _x32 _x31 _x38 _x33 t _x41
  have h1 : ¬ p true 4 5 := fun t => c747 h _x32 _x28 _x33 _x38 t _x41
  have h2 : ¬ p true 2 6 := fun t => c299 h _x26 _x22 _x32 t _x33 _x38
  have h3 : ¬ p true 0 4 := fun t => c487 h _x26 t _x41 _x32 _x28 _x35
  have h4 : ¬ p true 3 4 := fun t => c767 h _x32 _x28 _x35 _x38 t _x41
  have h5 : ¬ p true 3 6 := fun t => c303 h _x26 _x22 _x32 t _x33 _x35
  have h6 : ¬ p true 5 6 := fun t => c309 h _x23 _x22 _x32 t _x38 _x33
  exact c1843 h h3 h0 h4 h1 _x27 h2 h5 h6
theorem c12074 (_x15 : p false 2 6) (_x11 : p false 1 6) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p false 0 2 := fun t => c218 h _x4 t _x15 _x11 _x8 _x16
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 1 6 := fun t => c12073 h t h6 h0 _x35 h1 h2 h3 _x22 _x41 h4 _x27
  have h8 : ¬ p true 0 3 := fun t => c12072 h h7 t _x27 h6 h0 _x35 h1 h2 h3 _x22 _x41 h4
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 2 4 := fun t => c232 h _x4 h9 _x8 _x11 _x15 t
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c1536 h h5 _x7 _x12 h10 _x5 _x10 _x17 t)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c1535 h h5 _x7 _x12 h10 _x5 _x10 _x17 t)
  exact c560 h _x4 h9 _x8 _x11 h12 h11
theorem c12075 (_x11 : p false 1 6) (_x16 : p false 3 4) (_x5 : ¬ p false 0 5) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 2 6 := fun t => c12074 h t _x11 _x16 _x5 _x35 _x12 _x4 _x17 _x10 _x22 _x41 _x7 _x8 _x27
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c783 h h3 h4 h7 _x41 t h2
  have h9 : ¬ p true 1 6 := fun t => c299 h h0 _x22 t h7 h1 h2
  have h10 : ¬ p true 1 4 := fun t => c847 h h3 t _x41 h7 h1 h2
  have h11 : ¬ p true 0 4 := fun t => c727 h h0 t _x41 h7 h1 h2
  have h12 : ¬ p true 4 5 := fun t => c391 h h0 _x22 h4 h7 _x41 t
  have h13 : ¬ p true 3 6 := fun t => c271 h h0 _x22 h4 h7 t h2
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : ¬ p true 2 4 := fun t => c8228 h t _x27 h10 h13 h12 _x22 h8 h4 _x35 h11 _x41 h0
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c1859 h h11 h10 h16 h8 _x27 h9 h13 t)
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h19 : ¬ p true 0 3 := fun t => c295 h t _x22 h3 h17 h7 h1
  have h20 : ¬ p false 0 2 := fun t => c214 h h5 t h18 _x16 _x8 _x11
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c1530 h h20 _x7 _x12 h6 _x5 _x10 _x17 t)
  exact c550 h h5 h21 _x8 h14 h15 h22
theorem c12076 (_x32 : p true 1 6) (_x26 : p true 0 5) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 2 4 := fun t => c855 h _x32 _x31 _x38 _x33 t _x41
  have h2 : ¬ p true 4 5 := fun t => c747 h _x32 _x28 _x33 _x38 t _x41
  have h3 : ¬ p true 2 6 := fun t => c299 h _x26 _x22 _x32 t _x33 _x38
  have h4 : ¬ p true 0 4 := fun t => c487 h _x26 t _x41 _x32 _x28 _x35
  have h5 : ¬ p true 3 4 := fun t => c767 h _x32 _x28 _x35 _x38 t _x41
  have h6 : ¬ p true 3 6 := fun t => c303 h _x26 _x22 _x32 t _x33 _x35
  have h7 : ¬ p true 0 2 := fun t => c12073 h _x32 t _x26 _x35 _x33 _x38 _x31 _x22 _x41 _x28 _x27
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h1)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c1843 h h4 h1 h5 h2 _x27 h3 h6 t)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h6)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h12 : ¬ p true 1 4 := fun t => c749 h t _x28 _x33 _x38 h9 _x41
  have h13 : ¬ p false 1 4 := fun t => c210 h h0 h11 h8 t _x8 h10
  exact c9 h h13 h12
theorem c12077 (_x5 : ¬ p false 0 5) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h5 : ¬ p true 1 6 := fun t => c12076 h t h4 _x35 h0 h1 h2 _x22 _x41 h3 _x8 _x27
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c12075 h h6 t _x5 _x35 _x12 _x4 _x17 _x10 _x22 _x41 _x7 _x8 _x27
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c783 h h2 h3 t _x41 h8 h1
  have h10 : ¬ p true 2 4 := fun t => c27 h h4 _x22 h3 t h8 h1
  have h11 : ¬ p true 4 5 := fun t => c23 h h4 _x22 h3 h0 h8 t
  have h12 : ¬ p true 0 4 := fun t => c59 h t _x22 h2 _x35 h0 h8
  have h13 : ¬ p true 5 6 := fun t => c745 h h2 h3 h0 h8 _x41 t
  have h14 : ¬ p true 1 4 := fun t => c51 h h4 _x22 t h8 h0 _x35
  exact c1855 h h12 h14 h10 h11 _x27 h5 h9 h13
theorem c12078 (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x30 : ¬ p true 1 4) (_x25 : ¬ p true 0 4) (_x39 : ¬ p true 3 6) (_x32 : ¬ p true 1 6) (_x42 : p true 5 6) (_x16 : p false 3 4) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c1861 h _x25 _x30 t _x37 _x27 _x32 _x36 _x39)
  have h2 : ¬ p false 0 2 := fun t => c218 h _x4 t h0 _x11 _x8 _x16
  have h3 : ¬ p true 0 2 := fun t => c417 h t _x22 _x31 _x42 _x41 h1
  exact c2 h h2 h3
theorem c12079 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 4 5 := fun t => c620 h h4 _x5 t _x16 _x8 _x11
  have h6 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 _x16 _x8 _x11 t
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h9 : ¬ p true 1 6 := fun t => c747 h t h3 h0 h1 h7 _x41
  have h10 : ¬ p true 3 6 := fun t => c751 h h2 h3 h0 t _x41 h7
  have h11 : ¬ p true 0 4 := fun t => c25 h t _x22 h3 h0 h1 h7
  have h12 : ¬ p true 1 4 := fun t => c749 h t h3 h0 h1 h8 _x41
  have h13 : ¬ p true 3 4 := fun t => c745 h h2 h3 h0 t _x41 h8
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c12078 h t h13 h12 h11 h10 h9 h8 _x16 _x11 _x4 h2 _x22 _x41 _x8 _x27)
  have h15 : ¬ p true 0 2 := fun t => c413 h t _x22 h2 h7 _x41 h14
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 2 4 := fun t => c214 h h4 h16 t _x16 _x8 _x11
  have h18 : ¬ p false 2 6 := fun t => c218 h _x4 h16 t _x11 _x8 _x16
  exact c1512 h _x7 _x12 h17 h18 _x10 _x17 h5 h6
theorem c12080 (_x30 : ¬ p true 1 4) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x5 : p false 0 5) (_x33 : p true 2 3) (_x4 : p false 0 4) (_x38 : p true 3 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 3 6 := fun t => c588 h _x5 _x4 h1 _x8 t h0
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c18 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c763 h _x31 _x28 t _x41 h3 _x38
  have h5 : ¬ p true 4 5 := fun t => c751 h _x31 _x28 _x33 h3 _x41 t
  exact c1855 h _x25 _x30 h4 h5 _x27 _x32 _x36 _x42
theorem c12081 (_x11 : p false 1 6) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c12077 h t _x35 _x12 _x4 _x17 _x10 h0 _x41 _x7 _x8 _x27)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 3 4 := fun t => c12079 h t _x11 h1 _x12 _x4 _x17 _x10 h0 _x41 _x7 _x8 _x27
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c783 h h4 h5 t _x41 h7 h3
  have h9 : ¬ p true 1 6 := fun t => c767 h t h5 _x35 h3 h7 _x41
  have h10 : ¬ p true 0 4 := fun t => c59 h t h0 h4 _x35 h2 h7
  have h11 : ¬ p true 5 6 := fun t => c745 h h4 h5 h2 h7 _x41 t
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c12080 h t h11 h10 h9 h8 h1 h2 _x4 h3 h4 _x41 h5 _x8 _x27)
  have h15 : ¬ p true 0 5 := fun t => c51 h t h0 h14 h7 h2 _x35
  have h16 : ¬ p true 3 6 := fun t => c769 h h14 h5 _x35 h3 t _x41
  have h17 : ¬ p true 0 2 := fun t => c53 h t h0 h14 h7 h3 _x35
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h16)
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c1140 h h17 t h10 h15 h9 h8 h16 h11)
  have h20 : ¬ p false 1 4 := fun t => c588 h h1 _x4 t _x8 h18 h13
  have h21 : ¬ p true 2 4 := fun t => c61 h h19 h0 h4 _x35 t h7
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c1236 h _x1 _x7 h20 _x10 t _x12 h6 _x17)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  exact c232 h _x4 h22 _x8 _x11 h12 h23
theorem c12082 (_x9 : p false 1 4) (_x15 : p false 2 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c618 h _x6 _x5 _x19 _x9 _x8 t
  have h1 : ¬ p false 0 3 := fun t => c230 h _x6 t _x8 _x9 _x13 _x15
  exact c1224 h _x1 _x7 _x10 _x11 h1 _x12 _x17 h0
theorem c12083 (_x36 : ¬ p true 2 6) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : ¬ p true 3 4 := fun t => c767 h h2 h0 _x35 h1 t _x41
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p true 4 5 := fun t => c747 h h2 h0 h5 h1 t _x41
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h9 : ¬ p true 2 4 := fun t => c855 h h2 h8 h1 h5 t _x41
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h13 : ¬ p false 1 4 := fun t => c12082 h t h12 h7 h10 _x11 _x5 _x12 _x17 _x10 _x1 _x7 _x8 h11
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c749 h h14 h0 h5 h1 t _x41
  have h16 : ¬ p true 3 6 := fun t => c769 h h14 h0 _x35 h1 t _x41
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c1843 h t h9 h3 h6 _x27 _x36 h16 h15)
  have h19 : ¬ p false 0 3 := fun t => c684 h _x5 t h4 h10 h12 h17
  have h20 : ¬ p true 0 3 := fun t => c129 h h18 t h1 _x35 h0 h14
  exact c3 h h19 h20
theorem c12084 (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c12077 h t _x35 _x12 _x4 _x17 _x10 h3 _x41 _x7 _x8 _x27)
  have h7 : ¬ p false 1 6 := fun t => c12081 h t _x35 _x12 _x4 _x17 _x10 _x1 _x41 _x7 _x8 _x27
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h9 : ¬ p true 2 4 := fun t => c855 h h8 h2 h1 h0 t _x41
  have h10 : ¬ p true 4 5 := fun t => c747 h h8 h4 h0 h1 t _x41
  have h11 : ¬ p true 3 4 := fun t => c767 h h8 h4 _x35 h1 t _x41
  have h12 : ¬ p true 0 5 := fun t => c12076 h h8 t _x35 h0 h1 h2 h3 _x41 h4 _x8 _x27
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c12083 h t h7 h6 _x35 _x12 _x17 _x10 _x1 _x41 _x7 _x8 _x27)
  have h15 : ¬ p true 1 4 := fun t => c847 h h2 t _x41 h14 h0 h1
  have h16 : ¬ p true 0 4 := fun t => c409 h t h3 h2 _x35 h14 _x41
  have h17 : ¬ p true 0 3 := fun t => c301 h t h3 h8 h14 _x35 h1
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c1041 h t h17 h12 _x27 h15 h9 h11 h10)
  have h20 : ¬ p false 3 6 := fun t => c618 h h5 h6 h13 h18 _x8 t
  have h21 : ¬ p true 5 6 := fun t => c309 h h19 h3 h8 t h1 h0
  have h22 : ¬ p true 3 6 := fun t => c10398 h h1 h16 h2 h15 h21 h19 h3 h10 t _x35 h9 _x27
  exact c18 h h20 h22
theorem c12085 (_x16 : p false 3 4) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p false 4 5 := fun t => c806 h _x11 _x8 _x16 t _x14 h0
  have h7 : ¬ p false 0 2 := fun t => c218 h _x4 t h0 _x11 _x8 _x16
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h6 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c1536 h h7 _x7 _x12 t _x5 _x10 _x17 h6)
  have h11 : ¬ p true 3 6 := fun t => c751 h h4 h5 h2 t _x41 h8
  have h12 : ¬ p true 0 4 := fun t => c25 h t _x22 h5 h2 h3 h8
  have h13 : ¬ p true 3 4 := fun t => c23 h h1 _x22 h5 h2 t h8
  have h14 : ¬ p true 1 4 := fun t => c57 h h9 _x22 t h8 h3 h2
  have h15 : ¬ p false 5 6 := fun t => c802 h _x11 _x8 _x16 h10 _x14 t
  have h16 : ¬ p true 5 6 := fun t => c12078 h _x36 h13 h14 h12 h11 _x32 t _x16 _x11 _x4 h4 _x22 _x41 _x8 _x27
  exact c21 h h15 h16
theorem c12086 (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h2 : ¬ p true 2 5 := fun t => c12084 h t _x12 _x4 _x17 _x10 _x1 _x41 _x7 _x8 _x27
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p false 3 4 := fun t => c12085 h t _x32 _x36 _x11 _x5 h3 _x12 _x4 _x17 _x10 h7 _x41 _x7 _x8 _x27
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 0 4 := fun t => c141 h h1 t h10 h4 h8 h6
  have h12 : ¬ p true 5 6 := fun t => c745 h h6 h8 h4 h10 _x41 t
  have h13 : ¬ p true 4 5 := fun t => c23 h h1 h7 h8 h4 h10 t
  have h14 : ¬ p true 2 4 := fun t => c27 h h1 h7 h8 t h10 h5
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c1855 h h11 t h14 h13 _x27 _x32 _x36 h12)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h18 : ¬ p false 0 3 := fun t => c560 h _x4 t _x8 _x11 h15 h17
  have h19 : ¬ p true 3 6 := fun t => c523 h h1 h7 h16 _x41 t h5
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c1236 h _x1 _x7 t _x10 h18 _x12 h9 _x17)
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h19)
  exact c820 h h20 _x8 h21 h0 h3 h17
theorem c12087 (_x36 : ¬ p true 2 6) (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 2 5 := fun t => c12084 h t _x12 _x4 _x17 _x10 _x1 _x41 _x7 _x8 _x27
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c12086 h t _x36 _x11 _x5 _x12 _x4 _x17 _x10 _x1 _x41 _x7 _x8 _x27)
  have h9 : ¬ p true 4 5 := fun t => c747 h h8 h6 h3 h4 t _x41
  have h10 : ¬ p true 3 4 := fun t => c543 h h0 h5 h8 _x41 t h4
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  exact c806 h _x11 _x8 h12 h11 h2 h7
theorem c12088 (_x11 : p false 1 6) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 2 5 := fun t => c12084 h t _x12 _x4 _x17 _x10 _x1 _x41 _x7 _x8 _x27
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c12087 h t _x11 _x5 _x12 _x4 _x17 _x10 _x1 _x41 _x7 _x8 _x27)
  have h10 : ¬ p true 3 4 := fun t => c783 h h5 h7 h9 _x41 t h4
  have h11 : ¬ p true 1 6 := fun t => c299 h h0 h6 t h9 h3 h4
  have h12 : ¬ p true 1 4 := fun t => c847 h h5 t _x41 h9 h3 h4
  have h13 : ¬ p true 0 4 := fun t => c727 h h0 t _x41 h9 h3 h4
  have h14 : ¬ p true 4 5 := fun t => c391 h h0 h6 h7 h9 _x41 t
  have h15 : ¬ p true 3 6 := fun t => c271 h h0 h6 h7 h9 t h4
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1849 h h13 h12 h10 h14 _x27 h11 h15 t)
  have h20 : ¬ p false 0 2 := fun t => c454 h h8 t h2 h18 h17 _x11
  have h21 : ¬ p false 2 6 := fun t => c806 h _x11 _x8 h16 h18 h2 t
  have h22 : ¬ p true 0 3 := fun t => c295 h t h6 h5 h19 h9 h3
  have h23 : ¬ p true 2 4 := fun t => c385 h h0 h6 h7 t _x41 h19
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c1530 h h20 _x7 _x12 h21 _x5 _x10 _x17 t)
  have h25 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h22)
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  exact c682 h h8 h25 h16 h26 h2 h24
theorem c12089 (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c12084 h t _x12 _x4 _x17 _x10 _x1 _x41 _x7 _x8 _x27
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h0)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h9 : ¬ p false 1 6 := fun t => c12088 h t _x5 _x12 _x4 _x17 _x10 _x1 _x41 _x7 _x8 _x27
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 2 4 := fun t => c855 h h10 h4 h3 h2 t _x41
  have h12 : ¬ p true 4 5 := fun t => c747 h h10 h6 h2 h3 t _x41
  have h13 : ¬ p true 3 4 := fun t => c543 h h8 h5 h10 _x41 t h3
  have h14 : ¬ p true 2 6 := fun t => c299 h h8 h5 h10 t h2 h3
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h14)
  have h18 : ¬ p false 0 3 := fun t => c686 h h7 t h16 h15 h1 h17
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c1224 h _x1 _x7 _x10 h9 h18 _x12 _x17 t)
  have h21 : ¬ p true 5 6 := fun t => c357 h h8 h19 h2 h6 h10 t
  have h22 : ¬ p true 0 4 := fun t => c237 h t h19 h2 h6 h10 _x41
  have h23 : ¬ p false 1 4 := fun t => c820 h t _x8 h20 h17 h1 h15
  have h24 : p true 3 6 := Classical.byContradiction (fun t => c1843 h h22 h11 h13 h12 _x27 h14 t h21)
  have h25 : p true 1 4 := Classical.byContradiction (fun t => c9 h h23 t)
  exact c523 h h8 h5 h25 _x41 h24 h3
theorem c12090 (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c12089 h t _x12 _x4 _x17 _x10 _x1 _x41 _x7 _x8 _x27)
  have h1 : ¬ p true 2 5 := fun t => c12084 h t _x12 _x4 _x17 _x10 _x1 _x41 _x7 _x8 _x27
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h1)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p false 3 4 := fun t => c12079 h t _x11 h0 _x12 _x4 _x17 _x10 h5 _x41 _x7 _x8 _x27
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h h7 t)
  have h9 : ¬ p true 2 6 := fun t => c783 h h4 h6 t _x41 h8 h3
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c472 h h0 _x4 t _x11 h10 h2
  have h12 : ¬ p false 0 3 := fun t => c352 h h0 t _x8 _x11 h10 h2
  exact c1236 h _x1 _x7 h11 _x10 h12 _x12 h7 _x17
theorem c12091 (_x15 : p false 2 6) (_x19 : p false 4 5) (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x14 : p false 2 5) (_x12 : ¬ p false 2 3) (_x4 : p false 0 4) (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c12082 h t _x15 _x19 _x13 _x11 _x5 _x12 _x17 _x10 _x1 _x7 _x8 _x6
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c7969 h t _x12 _x11 _x4 _x1 _x14 _x15 _x10 _x5 h0 _x17)
  have h2 : ¬ p false 3 4 := fun t => c686 h _x6 h1 t _x19 _x14 _x15
  have h3 : ¬ p false 3 6 := fun t => c700 h _x4 h1 t _x15 _x14 _x19
  exact c1217 h _x1 h0 _x10 _x11 _x12 h2 _x17 h3
theorem c12092 (_x17 : ¬ p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c12045 h t _x17 _x10 _x1 _x20 _x7 _x29 _x27)
  have h7 : ¬ p false 2 3 := fun t => c12065 h t _x17 _x10 _x1 _x20 _x7 _x29 _x27
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 2 5 := fun t => c12084 h t h7 h6 _x17 _x10 _x1 h1 _x7 h3 _x27
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c12089 h t h7 h6 _x17 _x10 _x1 h1 _x7 h3 _x27)
  have h12 : ¬ p false 1 6 := fun t => c12090 h t h7 h6 _x17 _x10 _x1 h1 _x7 h3 _x27
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 2 4 := fun t => c855 h h13 h0 h5 h8 t h1
  have h15 : ¬ p true 4 5 := fun t => c747 h h13 h2 h8 h5 t h1
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h14)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p false 2 6 := fun t => c12091 h t h17 h16 h12 h11 h10 h7 h6 _x17 _x10 _x1 _x7 h3 h4
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 3 4 := fun t => c783 h h0 h2 h19 h1 t h5
  have h21 : ¬ p true 1 4 := fun t => c847 h h0 t h1 h19 h8 h5
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h21)
  have h24 : ¬ p false 3 6 := fun t => c732 h h4 h11 h10 h16 h22 t
  have h25 : ¬ p false 0 3 := fun t => c110 h h11 t h3 h23 h16 h10
  exact c1224 h _x1 _x7 _x10 h12 h25 h7 _x17 h24
theorem c12093 (_x38 : p true 3 5) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 1 6 := fun t => c12076 h t _x26 _x35 _x33 _x38 _x31 _x22 _x41 _x28 _x8 _x27
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 4 5 := fun t => c604 h h0 _x4 t _x17 _x8 h2
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c751 h _x31 _x28 _x33 t _x41 h4
  have h6 : ¬ p true 0 4 := fun t => c25 h t _x22 _x28 _x33 _x38 h4
  have h7 : ¬ p true 3 4 := fun t => c23 h _x26 _x22 _x28 _x33 t h4
  have h8 : ¬ p true 2 6 := fun t => c391 h _x26 _x22 _x28 t _x41 h4
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : ¬ p false 0 2 := fun t => c218 h _x4 t h10 h2 _x8 h9
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c12072 h h1 t _x27 h12 _x26 _x35 _x33 _x38 _x31 _x22 _x41 _x28
  have h14 : ¬ p true 1 4 := fun t => c57 h h12 _x22 t h4 _x38 _x33
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : ¬ p true 5 6 := fun t => c12078 h h8 h7 h14 h6 h5 h1 t h9 h2 _x4 _x31 _x22 _x41 _x8 _x27
  have h18 : ¬ p false 5 6 := fun t => c576 h _x4 h15 _x17 t h2 h16
  exact c21 h h18 h17
theorem c12094 (_x30 : ¬ p true 1 4) (_x32 : ¬ p true 1 6) (_x36 : ¬ p true 2 6) (_x37 : ¬ p true 3 4) (_x39 : ¬ p true 3 6) (_x11 : p false 1 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 5 6 := fun t => c586 h h1 _x4 h2 _x8 _x17 t
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h5 : ¬ p true 0 4 := fun t => c389 h t _x22 _x28 _x35 h4 _x41
  exact c12078 h _x36 _x37 _x30 h5 _x39 _x32 h4 h0 _x11 _x4 _x31 _x22 _x41 _x8 _x27
theorem c12095 (_x11 : p false 1 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p true 3 5 := fun t => c12093 h t _x35 _x4 _x26 _x33 _x17 _x31 _x22 _x41 _x28 h0 _x27
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 4 5 := fun t => c604 h h2 _x4 t _x17 h0 _x11
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h5 : ¬ p true 3 6 := fun t => c751 h _x31 _x28 _x33 t _x41 h4
  have h6 : ¬ p true 3 4 := fun t => c23 h _x26 _x22 _x28 _x33 t h4
  have h7 : ¬ p true 2 6 := fun t => c391 h _x26 _x22 _x28 t _x41 h4
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h10 : ¬ p false 0 2 := fun t => c218 h _x4 t h9 _x11 h0 h8
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c439 h _x26 h11 _x28 t _x41 h4
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c12094 h t h12 h7 h6 h5 _x11 _x35 _x4 _x17 _x31 _x22 _x41 _x28 h0 _x27)
  have h14 : ¬ p true 5 6 := fun t => c405 h h11 _x22 h13 _x41 t _x35
  have h15 : ¬ p true 0 3 := fun t => c115 h _x26 t _x33 _x28 h13 h4
  exact c1750 h h15 _x29 h6 h1 _x27 h12 h7 h14
theorem c12096 (_x40 : ¬ p true 4 5) (_x36 : ¬ p true 2 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x32 : p true 1 6) (_x35 : p true 2 5) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p true 3 6 := fun t => c303 h _x26 _x22 _x32 t _x33 _x35
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c9291 h t _x34 _x36 _x27 h2 _x33 _x25 _x35 _x22 _x40 _x26)
  have h6 : ¬ p false 0 3 := fun t => c694 h h3 t _x17 h4 h1 h0
  have h7 : ¬ p true 0 3 := fun t => c357 h _x26 t _x33 _x28 _x32 h5
  exact c3 h h6 h7
theorem c12097 (_x36 : ¬ p true 2 6) (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 3 6 := fun t => c303 h h0 h2 h3 t _x33 h1
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h4)
  have h6 : ¬ p true 2 4 := fun t => c423 h h0 h2 h3 _x41 t h1
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 4 := fun t => c487 h h0 t _x41 h3 h8 h1
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c12096 h t _x36 h9 h6 h3 h1 h0 _x33 _x17 h2 h8 _x27)
  have h13 : ¬ p true 0 2 := fun t => c425 h t h2 h3 _x41 h12 h1
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 4 5 := fun t => c638 h h10 h14 h7 t _x17 h5
  have h16 : ¬ p false 5 6 := fun t => c666 h _x4 h14 h11 t _x17 _x16
  have h17 : ¬ p false 1 4 := fun t => c210 h h10 h14 h7 t _x8 h5
  exact c1324 h _x1 _x7 h17 _x11 _x5 _x14 h15 h16
theorem c12098 (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 3 5 := fun t => c12093 h t h4 _x4 h0 _x33 _x17 _x31 h1 _x41 h2 h3 _x27
  have h6 : ¬ p false 1 6 := fun t => c12095 h t h4 _x4 h0 _x33 _x17 _x31 h1 _x41 h2 _x29 _x27
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c851 h h7 _x31 h4 _x33 t _x41
  have h9 : ¬ p true 2 4 := fun t => c423 h h0 h1 h7 _x41 t h4
  have h10 : ¬ p true 0 4 := fun t => c487 h h0 t _x41 h7 h2 h4
  have h11 : ¬ p true 3 6 := fun t => c303 h h0 h1 h7 t _x33 h4
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h13 : p true 2 6 := Classical.byContradiction (fun t => c12097 h t h12 h6 _x14 _x4 _x5 _x33 _x17 _x1 _x41 _x7 h3 _x27)
  have h14 : ¬ p true 1 4 := fun t => c403 h h0 h1 t _x41 h13 h4
  have h15 : ¬ p true 4 5 := fun t => c391 h h0 h1 h2 h13 _x41 t
  have h16 : ¬ p true 0 3 := fun t => c361 h h0 t _x33 h13 h7 _x31
  exact c1651 h h16 _x29 h5 h11 h10 h14 h9 h15
theorem c12099 (_x11 : p false 1 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c334 h _x6 t _x14 _x17 _x8 _x11
  have h1 : ¬ p false 4 5 := fun t => c604 h _x6 _x4 t _x17 _x8 _x11
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  have h4 : ¬ p true 2 6 := fun t => c413 h h2 _x22 _x31 h3 _x41 t
  have h5 : ¬ p true 3 4 := fun t => c23 h _x26 _x22 _x28 _x33 t h3
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  exact c718 h _x6 _x4 h7 _x17 _x14 h6
theorem c12100 (_x37 : p true 3 4) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 5 := fun t => c851 h _x32 _x31 t _x33 _x37 _x41
  have h1 : ¬ p true 5 6 := fun t => c745 h _x31 _x28 _x33 _x37 _x41 t
  have h2 : ¬ p true 3 5 := fun t => c543 h _x26 _x22 _x32 _x41 _x37 t
  have h3 : ¬ p true 0 2 := fun t => c189 h t _x22 _x32 _x41 _x37 _x33
  have h4 : ¬ p true 0 3 := fun t => c569 h _x26 t _x37 _x41 _x32 _x31
  have h5 : ¬ p true 0 4 := fun t => c141 h _x26 t _x37 _x33 _x28 _x31
  have h6 : ¬ p true 4 5 := fun t => c23 h _x26 _x22 _x28 _x33 _x37 t
  exact c1087 h h3 h4 h5 _x27 h0 h2 h6 h1
theorem c12101 (_x35 : p true 2 5) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x32 : p true 1 6) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c299 h _x26 _x22 _x32 _x36 _x33 t
  have h1 : ¬ p true 2 4 := fun t => c423 h _x26 _x22 _x32 _x41 t _x35
  have h2 : ¬ p true 3 6 := fun t => c303 h _x26 _x22 _x32 t _x33 _x35
  have h3 : ¬ p true 1 4 := fun t => c403 h _x26 _x22 t _x41 _x36 _x35
  exact c1651 h _x24 _x29 h0 h2 _x25 h3 h1 _x40
theorem c12102 (_x30 : ¬ p true 1 4) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x38 : ¬ p true 3 5) (_x32 : p true 1 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : ¬ p false 0 2 := fun t => c102 h _x4 t _x14 _x17 h0 h1
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 2 4 := fun t => c449 h _x26 h3 t _x41 _x32 _x31
  have h5 : ¬ p true 3 6 := fun t => c329 h _x26 h3 _x33 t _x32 _x31
  exact c1651 h _x24 _x29 _x38 h5 _x25 _x30 h4 _x40
theorem c12103 (_x4 : p false 0 4) (_x5 : ¬ p false 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c12098 h t _x4 _x5 _x33 _x17 _x31 _x1 _x41 _x7 _x29 _x27)
  have h6 : ¬ p false 1 6 := fun t => c12099 h t h5 _x4 h0 _x33 _x17 _x31 h1 _x41 h2 h3 h4
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c12100 h t h7 h0 _x33 _x31 h1 _x41 h2 _x27
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c718 h h4 _x4 h9 _x17 h5 t
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 3 5 := fun t => c299 h h0 h1 h7 h11 _x33 t
  have h13 : ¬ p true 4 5 := fun t => c391 h h0 h1 h2 h11 _x41 t
  have h14 : ¬ p true 0 4 := fun t => c489 h h0 t _x41 h11 h2 _x31
  have h15 : ¬ p true 0 3 := fun t => c361 h h0 t _x33 h11 h7 _x31
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h17 : ¬ p true 2 5 := fun t => c12101 h t h15 h14 h13 h11 h7 h0 _x33 h1 _x41 _x29
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c12102 h t h15 h14 h13 h12 h7 h5 _x4 h0 _x33 _x17 _x31 _x41 _x29)
  have h19 : ¬ p true 0 2 := fun t => c463 h h0 t h11 _x41 h18 _x31
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c1087 h h19 h15 h14 _x27 h17 h12 h13 t)
  have h22 : ¬ p false 3 6 := fun t => c650 h h4 h20 h5 h16 h9 t
  have h23 : ¬ p true 3 6 := fun t => c265 h h0 h1 h2 _x33 t h21
  exact c18 h h22 h23
theorem c12104 (_x19 : p false 4 5) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x14 : ¬ p false 2 5) (_x36 : ¬ p true 2 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h7 : ¬ p true 3 4 := fun t => c141 h h5 h6 t h4 h3 _x31
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 2 4 := fun t => c814 h h1 h9 _x17 _x19 t h2
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c936 h _x1 t _x4 _x5 _x7 _x12 h11 _x14)
  have h14 : ¬ p true 3 5 := fun t => c63 h h6 h8 _x31 t h4 h12
  have h15 : ¬ p false 1 4 := fun t => c550 h h10 h13 h9 t _x19 h0
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c1750 h t _x29 h7 h14 _x27 _x32 _x36 _x42)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  exact c119 h h5 h16 h4 h12 h17 _x31
theorem c12105 (_x14 : ¬ p false 2 5) (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p false 0 4 := fun t => c12103 h t _x5 h1 _x17 _x31 _x1 _x41 _x7 _x29 _x27
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 3 4 := fun t => c141 h h2 h4 t h1 h0 _x31
  have h6 : ¬ p true 2 6 := fun t => c489 h h2 h4 _x41 t h0 _x31
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 1 6 := fun t => c487 h h2 h4 _x41 t h0 h8
  have h10 : ¬ p true 5 6 := fun t => c389 h h4 h7 h0 h8 t _x41
  have h11 : ¬ p false 4 5 := fun t => c12104 h t h10 h9 _x14 h6 h3 _x5 _x12 _x17 _x31 _x1 _x7 _x29 _x27
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 3 5 := fun t => c25 h h4 h7 h0 h1 t h12
  have h14 : ¬ p true 0 3 := fun t => c117 h h4 t h1 h0 _x31 h12
  exact c1750 h h14 _x29 h5 h13 _x27 h9 h6 h10
theorem c12106 (_x11 : p false 1 6) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x26 : p true 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c141 h _x26 _x25 t _x33 _x28 _x31
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h0)
  have h2 : ¬ p true 2 6 := fun t => c489 h _x26 _x25 _x41 t _x28 _x31
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 0 2 := fun t => c334 h h5 t _x14 _x17 h4 _x11
  have h7 : ¬ p false 4 5 := fun t => c806 h _x11 h4 h1 t _x14 h3
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : ¬ p true 5 6 := fun t => c437 h _x25 h8 _x28 _x31 t _x41
  have h11 : ¬ p true 1 6 := fun t => c439 h _x26 h8 _x28 t _x41 h9
  have h12 : ¬ p true 3 5 := fun t => c25 h _x25 _x22 _x28 _x33 t h9
  have h13 : ¬ p true 0 3 := fun t => c117 h _x25 t _x33 _x28 _x31 h9
  exact c1750 h h13 _x29 h0 h12 _x27 h11 h2 h10
theorem c12107 (_x5 : ¬ p false 0 5) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h8 : ¬ p false 0 4 := fun t => c12103 h t _x5 h0 h1 h2 _x1 h4 _x7 _x29 _x27
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c489 h h7 h9 h4 t h5 h2
  have h11 : ¬ p true 3 4 := fun t => c141 h h7 h9 t h0 h5 h2
  have h12 : ¬ p true 3 6 := fun t => c145 h h9 h3 h5 h0 t h4
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c12105 h t _x5 _x12 h1 h2 _x1 h4 _x7 _x29 _x27)
  have h16 : ¬ p false 1 6 := fun t => c12106 h t h15 h9 h7 h0 h1 h2 h3 h4 h5 _x29 _x27
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c487 h h7 h9 h4 h17 h5 t
  have h19 : ¬ p true 0 3 := fun t => c237 h h9 t h0 h5 h17 h4
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c686 h h6 h20 h14 t h15 h13
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 h16 h8 t h21 _x20)
  have h24 : ¬ p true 0 2 := fun t => c439 h h7 t h5 h17 h4 h22
  have h25 : ¬ p true 3 5 := fun t => c747 h h17 h5 h0 t h22 h4
  have h26 : ¬ p false 5 6 := fun t => c682 h h6 h20 h14 h23 h15 t
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c8040 h t h22 h24 h18 h19 h11 h3 h25 h12 h4 h7)
  have h28 : p true 5 6 := Classical.byContradiction (fun t => c21 h h26 t)
  exact c4706 h h27 h5 h4 h17 h28 h12 h22 _x29 h11 h7
theorem c12108 (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 0 2 := fun t => c338 h _x5 t h0 _x11 _x8 _x17
  have h3 : ¬ p false 4 5 := fun t => c604 h h1 _x4 t _x17 _x8 _x11
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h h3 t)
  have h6 : ¬ p true 3 6 := fun t => c751 h _x31 _x28 _x33 t _x41 h5
  have h7 : ¬ p true 3 4 := fun t => c69 h h4 _x22 _x31 h5 t _x33
  have h8 : ¬ p true 1 6 := fun t => c425 h h4 _x22 t _x41 h5 _x35
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c12094 h t h8 _x36 h7 h6 _x11 _x35 _x4 _x17 _x31 _x22 _x41 _x28 _x8 _x27)
  have h11 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 h9 _x8 _x11 t
  have h12 : ¬ p true 5 6 := fun t => c405 h h4 _x22 h10 _x41 t _x35
  exact c21 h h11 h12
theorem c12109 (_x2 : p false 0 2) (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x16 : p false 3 4) (_x11 : ¬ p false 1 6) (_x15 : p false 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) : False := by
  have h0 : ¬ p false 5 6 := fun t => c666 h _x4 _x2 _x15 t _x17 _x16
  have h1 : ¬ p false 3 6 := fun t => c11642 h t _x11 _x20 _x15 _x1 _x2 _x7 _x19 _x17 _x13 _x5
  exact c1562 h _x7 _x12 _x13 _x14 _x11 h1 _x20 h0
theorem c12110 (_x2 : ¬ p false 0 2) (_x13 : ¬ p false 2 4) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c13 h _x13 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c1171 h _x1 t _x10 _x11 _x2 _x12 _x13 _x14)
  have h5 : ¬ p true 5 6 := fun t => c417 h h3 h2 h1 t _x41 h0
  have h6 : ¬ p false 5 6 := fun t => c586 h _x6 _x4 h4 _x8 _x17 t
  exact c21 h h6 h5
theorem c12111 (_x36 : ¬ p true 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c12107 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p false 1 6 := fun t => c12108 h t _x36 h0 _x4 h1 h2 h3 h4 h5 h6 h7 h8 _x27
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 3 4 := fun t => c851 h h12 h4 h0 h2 t h6
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c736 h h9 h1 h3 h14 t h10
  have h16 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h17 : ¬ p true 0 5 := fun t => c423 h t h5 h12 h6 h16 h0
  have h18 : ¬ p true 3 5 := fun t => c855 h h12 h4 t h2 h16 h6
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c12110 h t h15 h11 _x14 _x4 _x12 h3 _x10 _x1 h6 h8 h9)
  have h20 : ¬ p false 5 6 := fun t => c666 h _x4 h19 h10 t h3 h14
  have h21 : ¬ p false 4 5 := fun t => c12109 h h19 t h15 h14 h11 h10 _x14 _x4 h1 _x12 h3 _x1 _x20 _x7
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h24 : ¬ p true 0 4 := fun t => c389 h t h5 h7 h0 h22 h6
  have h25 : ¬ p true 0 2 := fun t => c417 h t h5 h4 h22 h6 h16
  have h26 : ¬ p true 3 6 := fun t => c751 h h4 h7 h2 t h6 h23
  exact c988 h h25 h24 h17 _x27 _x29 h13 h18 h26
theorem c12112 (_x11 : p false 1 6) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 0 4 := fun t => c409 h t _x22 _x31 h1 _x36 h0
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 4 5 := fun t => c604 h h6 _x4 t _x17 h5 _x11
  have h8 : ¬ p true 0 5 := fun t => c12095 h _x11 h1 _x4 t h3 _x17 _x31 _x22 h0 h4 _x29 _x27
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : ¬ p true 3 6 := fun t => c751 h _x31 h4 h3 t h0 h9
  have h11 : ¬ p true 0 2 := fun t => c413 h t _x22 _x31 h9 h0 _x36
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h14 : ¬ p false 1 4 := fun t => c592 h _x5 _x4 t _x11 h12 _x17
  have h15 : ¬ p false 2 6 := fun t => c338 h _x5 h13 t _x11 h5 _x17
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c1462 h _x7 _x12 _x14 h15 h14 t h7 _x20)
  have h18 : ¬ p true 3 5 := fun t => c847 h _x31 h16 h0 _x36 h3 t
  have h19 : ¬ p false 5 6 := fun t => c596 h _x5 _x4 h17 h5 _x11 t
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c988 h h11 h2 h8 _x27 _x29 t h18 h10)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h19 t)
  exact c837 h _x31 h16 h20 h3 _x36 h21
theorem c12113 (_x15 : p false 2 6) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p true 3 4 := fun t => c851 h h4 h2 h0 h1 t h3
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p false 2 4 := fun t => c736 h _x6 _x5 _x17 h6 t _x15
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c12110 h t h7 _x11 _x14 _x4 _x12 _x17 _x10 _x1 h3 _x8 _x6)
  exact c12109 h h8 _x19 h7 h6 _x11 _x15 _x14 _x4 _x5 _x12 _x17 _x1 _x20 _x7
theorem c12114 (_x38 : p true 3 5) (_x15 : ¬ p false 2 6) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x14 : ¬ p false 2 5) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : ¬ p true 3 4 := fun t => c851 h _x32 h3 h1 h2 t _x41
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c12076 h _x32 t h1 h2 _x38 h3 h6 _x41 _x28 _x8 _x27
  have h9 : ¬ p true 2 4 := fun t => c855 h _x32 h3 _x38 h2 t _x41
  have h10 : ¬ p true 1 4 := fun t => c847 h h3 t _x41 _x36 h2 _x38
  have h11 : ¬ p true 0 3 := fun t => c301 h t h6 _x32 _x36 h1 _x38
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h9)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c1041 h t h11 h8 _x27 h10 h9 h4 _x40)
  have h15 : ¬ p false 0 2 := fun t => c90 h _x5 t h12 h13 _x8 _x17
  have h16 : ¬ p false 3 6 := fun t => c10983 h h13 _x14 h5 _x10 h15 h0 t _x17 _x15 _x1 _x12 h7 _x5
  have h17 : ¬ p true 3 6 := fun t => c293 h h14 h6 h3 _x38 t _x36
  exact c18 h h16 h17
theorem c12115 (_x26 : p true 0 5) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c409 h t _x22 _x31 _x35 _x36 _x41
  have h1 : ¬ p true 0 3 := fun t => c361 h _x26 t _x33 _x36 _x32 _x31
  exact c12101 h _x35 h1 h0 _x40 _x36 _x32 _x26 _x33 _x22 _x41 _x29
theorem c12116 (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c417 h _x23 _x22 _x31 _x42 _x41 t
  have h1 : ¬ p true 1 4 := fun t => c405 h _x23 _x22 t _x41 _x42 _x35
  have h2 : ¬ p true 3 6 := fun t => c297 h _x23 _x22 _x31 _x42 t _x33
  exact c1651 h _x24 _x29 _x38 h2 _x25 h1 h0 _x40
theorem c12117 (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x19 : p false 4 5) (_x11 : ¬ p false 1 6) (_x25 : ¬ p true 0 4) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p true 3 4 := fun t => c851 h h3 _x31 h0 h1 t h2
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c988 h _x23 _x25 _x26 _x27 _x29 h4 _x38 t)
  have h9 : ¬ p true 1 4 := fun t => c849 h _x31 t h2 h8 h1 h0
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c90 h _x5 h7 t h10 h5 _x17
  have h12 : ¬ p false 5 6 := fun t => c586 h h6 _x4 h10 h5 _x17 t
  have h13 : ¬ p false 3 6 := fun t => c618 h h6 _x5 _x19 h10 h5 t
  exact c1562 h _x7 _x12 h11 _x14 _x11 h13 _x20 h12
theorem c12118 (_x42 : p true 5 6) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x32 : p true 1 6) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x33 : p true 2 3) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c307 h t _x22 _x32 _x42 _x35 _x33
  exact c12116 h _x23 h0 _x42 _x38 _x40 _x25 _x35 _x33 _x31 _x22 _x41 _x29
theorem c12119 (_x40 : ¬ p true 4 5) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c12107 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c12111 h t _x14 _x4 _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h8 : ¬ p false 1 6 := fun t => c12112 h t h7 _x14 _x4 h6 _x12 h5 h2 h4 _x20 _x7 _x29 _x27
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c851 h h9 h2 h0 h1 t h3
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h12 : ¬ p true 0 4 := fun t => c409 h t h4 h2 h0 h7 h3
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h17 : ¬ p false 2 6 := fun t => c12113 h t h16 h8 _x14 _x4 h6 _x12 h5 _x10 _x1 _x20 _x7 h14 h15
  have h18 : ¬ p true 3 5 := fun t => c12114 h t h17 _x40 h9 h7 _x14 h6 _x12 h5 _x10 _x1 h3 h13 h14 _x27
  have h19 : ¬ p true 0 5 := fun t => c12115 h t _x40 h9 h7 h0 h1 h2 h4 h3 _x29
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c12117 h t h19 h18 h16 h8 h12 _x14 _x4 h6 _x12 h5 h2 _x20 _x7 _x29 _x27)
  have h21 : ¬ p true 5 6 := fun t => c12118 h t h20 h18 _x40 h9 h12 h0 h1 h2 h4 h3 _x29
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h23 : ¬ p false 1 4 := fun t => c586 h h15 _x4 t h14 h5 h22
  have h24 : p false 0 2 := Classical.byContradiction (fun t => c1169 h _x1 h23 _x10 h8 t _x12 _x14 h17)
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c1167 h _x1 h23 _x10 h8 _x12 t _x14 h17)
  exact c634 h h15 h24 h25 h11 h5 h22
theorem c12120 (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c12107 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c12111 h t _x14 _x4 _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h9 : ¬ p true 0 4 := fun t => c409 h t h4 h3 h7 h8 h5
  have h10 : ¬ p false 1 6 := fun t => c12112 h t h8 _x14 _x4 h0 _x12 h2 h3 h4 _x20 _x7 _x29 _x27
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 3 4 := fun t => c851 h h11 h3 h7 h1 t h5
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c12119 h t _x14 _x4 _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h14 : ¬ p true 3 6 := fun t => c751 h h3 h6 h1 t h5 h13
  have h15 : ¬ p true 0 5 := fun t => c391 h t h4 h6 h8 h5 h13
  have h16 : ¬ p true 0 2 := fun t => c413 h t h4 h3 h13 h5 h8
  have h17 : ¬ p true 3 5 := fun t => c747 h h11 h6 h1 t h13 h5
  exact c988 h h16 h9 h15 _x27 _x29 h12 h17 h14
theorem c12121 (_x11 : p false 1 6) (_x37 : p true 3 4) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c334 h _x6 t _x14 _x17 _x8 _x11
  have h1 : ¬ p false 4 5 := fun t => c604 h _x6 _x4 t _x17 _x8 _x11
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c69 h h2 _x22 _x31 h3 _x37 _x33
theorem c12122 (_x15 : p false 2 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 3 4 := fun t => c718 h h5 _x4 t _x17 _x14 _x15
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c745 h h1 h4 h0 h7 h3 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c586 h h5 _x4 t _x8 _x17 h9
  have h11 : ¬ p false 2 4 := fun t => c10898 h _x4 h10 h9 _x7 h6 _x17 _x1 _x12 _x15 t _x5
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h11 t)
  have h13 : ¬ p false 1 6 := fun t => c12121 h t h7 _x14 _x4 h0 _x17 h1 h2 _x8 h5
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c1272 h _x1 _x7 _x10 h13 h11 h6 t _x20)
  have h16 : ¬ p true 2 5 := fun t => c851 h h14 h1 t h0 h7 h3
  have h17 : ¬ p true 0 2 := fun t => c189 h t h2 h14 h3 h7 h0
  have h18 : ¬ p true 0 3 := fun t => c187 h t h2 h14 h3 h12 h0
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h20 : ¬ p false 3 6 := fun t => c11642 h t h13 _x20 _x15 _x1 h19 _x7 h15 _x17 h11 _x5
  have h21 : p true 3 6 := Classical.byContradiction (fun t => c18 h h20 t)
  have h22 : ¬ p true 0 4 := fun t => c145 h t h2 h4 h0 h21 h3
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c11658 h h8 h16 h22 h17 h18 h21 h3 h4 t h12 _x27)
  exact c859 h h14 h1 h23 h12 h0 h21
theorem c12123 (_x11 : p false 1 6) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c334 h _x6 t _x14 _x17 _x8 _x11
  have h1 : ¬ p false 4 5 := fun t => c604 h _x6 _x4 t _x17 _x8 _x11
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h1 t)
  exact c413 h h2 _x22 _x31 h3 _x41 _x36
theorem c12124 (_x38 : p true 3 5) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c855 h _x32 _x31 _x38 _x33 t _x41
  have h1 : ¬ p true 3 6 := fun t => c293 h _x23 _x22 _x31 _x38 t _x36
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c710 h _x6 _x4 h2 _x14 _x17 h3
theorem c12125 (_x21 : p false 5 6) (_x35 : p true 2 5) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h3 : ¬ p false 1 6 := fun t => c12123 h t h2 _x14 _x4 _x17 h1 h0 _x41 _x8 _x6
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p true 3 4 := fun t => c851 h h4 h1 _x35 h5 t _x41
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c586 h _x6 _x4 t _x8 _x17 _x21
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c175 h t h0 h9 _x41 h2 h5
  have h11 : ¬ p true 3 6 := fun t => c849 h h1 h9 _x41 t h5 _x35
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : ¬ p false 2 4 := fun t => c682 h _x6 h12 h7 t _x14 _x21
  have h15 : ¬ p false 0 2 := fun t => c654 h _x4 t _x14 _x21 h13 h7
  exact c1170 h _x1 h8 _x10 h3 h15 _x12 h14 _x15
theorem c12126 (_x23 : p true 0 2) (_x42 : p true 5 6) (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 1 6 := fun t => c12123 h t _x36 _x14 _x4 _x17 _x31 _x22 _x41 h0 _x6
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p true 0 3 := fun t => c307 h t _x22 h2 _x42 _x35 _x33
  have h4 : ¬ p true 0 4 := fun t => c409 h t _x22 _x31 _x35 _x36 _x41
  have h5 : ¬ p true 3 5 := fun t => c12124 h t _x23 h2 _x36 _x14 _x4 _x33 _x17 _x31 _x22 _x41 _x6
  exact c12116 h _x23 h3 _x42 h5 _x40 h4 _x35 _x33 _x31 _x22 _x41 _x29
theorem c12127 (_x35 : p true 2 5) (_x40 : ¬ p true 4 5) (_x15 : ¬ p false 2 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h6 : ¬ p false 1 6 := fun t => c12123 h t h5 _x14 _x4 _x17 h4 h3 h2 h1 _x6
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 3 4 := fun t => c851 h h7 h4 _x35 h8 t h2
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c12125 h t _x35 _x15 _x14 _x4 _x12 _x17 _x10 _x1 h2 h1 _x6
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c12126 h t h12 _x35 _x40 h5 _x14 _x4 h8 _x17 h4 h3 h2 _x29 _x6
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c102 h _x4 h14 _x14 _x17 h1 t
  have h16 : ¬ p false 3 6 := fun t => c650 h _x6 h14 _x14 h0 h10 t
  exact c1372 h _x1 _x7 h15 _x10 _x15 h16 _x20 h11
theorem c12128 (_x42 : p true 5 6) (_x23 : p true 0 2) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 2 4 := fun t => c417 h _x23 _x22 _x31 _x42 _x41 t
  have h1 : ¬ p true 3 6 := fun t => c297 h _x23 _x22 _x31 _x42 t _x33
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h0)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  exact c710 h _x6 _x4 h2 _x14 _x17 h3
theorem c12129 (_x23 : p true 0 2) (_x35 : ¬ p true 2 5) (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : ¬ p false 1 6 := fun t => c12123 h t _x36 _x14 _x4 _x17 _x31 _x22 _x41 h0 _x6
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h3 : ¬ p true 3 4 := fun t => c189 h _x23 _x22 h2 _x41 t _x33
  have h4 : ¬ p true 5 6 := fun t => c12128 h t _x23 _x14 _x4 _x33 _x17 _x31 _x22 _x41 _x6
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h6 : ¬ p false 1 4 := fun t => c586 h _x6 _x4 t h0 _x17 h5
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : ¬ p true 0 3 := fun t => c175 h t _x22 h7 _x41 _x36 _x33
  have h9 : ¬ p true 3 6 := fun t => c177 h _x23 _x22 h7 _x41 t _x33
  have h10 : ¬ p true 0 5 := fun t => c463 h t _x23 _x36 _x41 h7 _x31
  exact c1698 h h8 _x29 h3 h9 h10 _x35 _x40 h4
theorem c12130 (_x42 : p true 5 6) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x5 : p false 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p true 3 4 := fun t => c745 h _x31 _x28 _x33 t _x41 _x42
  have h2 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c650 h _x6 _x2 _x14 _x19 h2 t
  have h4 : ¬ p false 2 4 := fun t => c10762 h h2 _x28 _x2 _x3 _x4 _x9 _x1 _x33 _x17 _x14 t _x6 _x5
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h3 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  exact c829 h _x31 h0 h6 _x33 h5 _x42
theorem c12131 (_x40 : ¬ p true 4 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c12120 h t _x4 _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c12107 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h8 : ¬ p false 2 6 := fun t => c12122 h t h6 _x4 h7 _x12 h5 _x10 _x1 _x20 _x7 h1 _x27
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 1 6 := fun t => c12123 h t h9 h6 _x4 h5 h4 h3 h2 h1 h0
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h13 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h15 : ¬ p true 2 5 := fun t => c12127 h t _x40 h8 h6 _x4 _x12 h5 _x10 _x1 _x20 _x7 _x29 h0
  have h16 : ¬ p true 0 2 := fun t => c12129 h t h15 _x40 h9 h6 _x4 h12 h5 h4 h3 h2 _x29 h0
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 1 4 := fun t => c102 h _x4 h17 h6 h5 h1 t
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c847 h h4 h19 h2 h9 h12 t
  have h21 : ¬ p true 0 3 := fun t => c175 h t h3 h19 h2 h9 h12
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h23 : ¬ p true 5 6 := fun t => c12130 h t h22 h18 h17 h14 h6 _x4 h7 h12 h5 h4 _x1 h2 h13 h0
  have h24 : p true 0 4 := Classical.byContradiction (fun t => c1087 h h16 h21 t _x27 h15 h20 _x40 h23)
  have h25 : ¬ p true 0 5 := fun t => c489 h t h24 h2 h9 h13 h4
  have h26 : ¬ p true 3 4 := fun t => c179 h h24 h3 h11 h9 h12 t
  have h27 : ¬ p true 3 6 := fun t => c145 h h24 h3 h13 h12 t h2
  exact c1698 h h21 _x29 h26 h27 h25 h15 _x40 h23
theorem c12132 (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c12107 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c12120 h t _x4 _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h10 : ¬ p false 2 6 := fun t => c12122 h t h9 _x4 h0 _x12 h2 _x10 _x1 _x20 _x7 h7 _x27
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p false 1 6 := fun t => c12123 h t h11 h9 _x4 h2 h3 h4 h5 h7 h8
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c12131 h t _x4 _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h15 : ¬ p true 3 6 := fun t => c751 h h3 h6 h1 t h5 h14
  have h16 : ¬ p true 0 5 := fun t => c391 h t h4 h6 h11 h5 h14
  have h17 : ¬ p true 0 2 := fun t => c413 h t h4 h3 h14 h5 h11
  have h18 : ¬ p true 3 5 := fun t => c747 h h13 h6 h1 t h14 h5
  have h19 : ¬ p true 3 4 := fun t => c861 h h13 h3 h14 t h1 h11
  have h20 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h15)
  have h21 : p true 0 4 := Classical.byContradiction (fun t => c988 h h17 t h16 _x27 _x29 h19 h18 h15)
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h24 : ¬ p true 5 6 := fun t => c393 h h21 h4 h6 h11 t h14
  have h25 : ¬ p false 5 6 := fun t => c654 h _x4 h22 h9 t h20 h23
  exact c21 h h25 h24
theorem c12133 (_x19 : p false 4 5) (_x13 : ¬ p false 2 4) (_x15 : p false 2 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x18 : p false 3 6) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c620 h _x6 _x5 _x19 _x16 _x8 t
  have h1 : ¬ p false 1 4 := fun t => c618 h _x6 _x5 _x19 t _x8 _x18
  have h2 : ¬ p false 0 2 := fun t => c658 h _x5 t _x15 _x18 _x16 _x19
  exact c1171 h _x1 h1 _x10 h0 h2 _x12 _x13 _x14
theorem c12134 (_x14 : ¬ p false 2 5) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h5 : ¬ p true 3 6 := fun t => c145 h h4 h2 h0 h1 t h3
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h5)
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : ¬ p true 3 4 := fun t => c59 h h4 h2 h7 h8 h1 t
  have h10 : ¬ p true 2 6 := fun t => c409 h h4 h2 h7 h8 t h3
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : ¬ p false 2 4 := fun t => c736 h _x6 _x5 _x17 h11 t h12
  have h14 : ¬ p false 4 5 := fun t => c12133 h t h13 h12 h11 _x14 h6 _x5 _x12 _x10 _x1 _x8 _x6
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c1274 h _x1 _x7 _x10 t _x4 h13 h14 _x20)
  have h16 : ¬ p false 0 2 := fun t => c338 h _x5 t h12 h15 _x8 _x17
  have h17 : ¬ p false 1 4 := fun t => c616 h _x6 _x5 _x17 h11 t h15
  exact c1484 h h16 _x7 _x12 _x14 _x4 h17 h14 _x20
theorem c12135 (_x11 : p false 1 6) (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x5 : p false 0 5) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 3 6 := fun t => c145 h _x25 _x22 _x28 _x33 t _x41
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 1 4 := fun t => c820 h t h0 h3 h1 _x14 _x19
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p false 0 2 := fun t => c334 h h6 t _x14 _x17 h0 _x11
  have h8 : ¬ p false 3 4 := fun t => c806 h _x11 h0 t _x19 _x14 h1
  have h9 : ¬ p true 0 5 := fun t => c12106 h _x11 _x14 _x25 t _x33 _x17 _x31 _x22 _x41 _x28 _x29 _x27
  have h10 : ¬ p false 0 3 := fun t => c352 h _x5 t h0 _x11 h1 _x14
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c10742 h _x31 t h11 _x25 h2 h12 _x36 h5 _x22 _x33 _x27 h9)
  exact c201 h h13 h11 _x28 h14 _x41 h12
theorem c12136 (_x19 : p false 4 5) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c12107 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h5 : ¬ p false 0 4 := fun t => c12132 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c12134 h t h5 h4 _x12 h3 _x10 _x1 _x20 _x7 h2 h1)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h12 : ¬ p true 3 6 := fun t => c145 h h11 h9 h7 h8 t h10
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h12)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h15 : ¬ p false 1 6 := fun t => c12135 h t _x19 _x36 h6 h11 h4 h8 h3 h14 h9 h10 h7 _x29 _x27
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c237 h h11 t h8 h7 h16 h10
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c12032 h t h18 h15 h4 h6 h0 h13 h5 _x10 _x1 _x20 _x7 h1
  have h20 : ¬ p false 2 4 := fun t => c698 h h4 h18 h13 h0 t _x19
  exact c1275 h _x1 _x7 _x10 h15 h5 h20 h19 _x20
theorem c12137 (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c12107 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h4 : ¬ p false 0 4 := fun t => c12132 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c12134 h t h4 h3 _x12 h2 _x10 _x1 _x20 _x7 h1 h0)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h11 : ¬ p true 3 6 := fun t => c145 h h10 h8 h6 h7 t h9
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h15 : ¬ p false 4 5 := fun t => c12136 h t _x36 _x12 _x10 _x1 _x20 _x7 _x29 _x27
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c117 h h10 t h7 h6 h13 h16
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c352 h h3 h18 h1 t h14 h5
  have h20 : ¬ p false 3 4 := fun t => c12032 h t h18 h19 h3 h5 h14 h12 h4 _x10 _x1 _x20 _x7 h0
  exact c1273 h _x1 _x7 _x10 h19 h4 h20 h15 _x20
theorem c12138 (_x15 : p false 2 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x18 : p false 3 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c352 h _x5 _x3 _x8 t _x15 _x14
  have h1 : ¬ p false 3 4 := fun t => c686 h _x6 _x3 t _x19 _x14 _x15
  have h2 : ¬ p false 2 4 := fun t => c698 h _x5 _x3 _x18 _x15 t _x19
  exact c1275 h _x1 _x7 _x10 h0 _x4 h2 h1 _x20
theorem c12139 (_x11 : p false 1 6) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 0 2 := fun t => c334 h _x6 t _x14 _x17 _x8 _x11
  have h1 : ¬ p false 3 4 := fun t => c620 h _x6 _x5 _x19 t _x8 _x11
  exact c1480 h h0 _x7 _x12 _x15 _x4 _x9 h1 _x20
theorem c12140 (_x40 : ¬ p true 4 5) (_x36 : p true 2 6) (_x4 : ¬ p false 0 4) (_x5 : p false 0 5) (_x12 : ¬ p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x6 : p false 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 2 5 := fun t => c409 h h1 h3 h2 t _x36 h0
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 0 5 := fun t => c489 h t h1 h0 _x36 h5 h2
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c12134 h t _x4 _x5 _x12 _x17 _x10 _x1 _x20 _x7 h7 _x6)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : ¬ p true 3 6 := fun t => c145 h h1 h3 h5 h9 t h0
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h10)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h13 : ¬ p false 1 4 := fun t => c618 h _x6 _x5 h12 t h7 h11
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 0 3 := fun t => c175 h t h3 h14 h0 _x36 h9
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c12138 h t h16 h12 h8 h11 _x4 _x5 _x10 _x1 _x20 _x7 h7 _x6
  have h18 : ¬ p false 1 6 := fun t => c12139 h t h17 h13 h12 h8 _x4 _x5 _x12 _x17 _x20 _x7 h7 _x6
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 3 4 := fun t => c179 h h1 h3 h19 _x36 h9 t
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c1698 h h15 _x29 h20 h10 h6 h4 _x40 t)
  have h23 : ¬ p false 2 4 := fun t => c732 h _x6 _x5 h8 t h21 h11
  have h24 : ¬ p true 2 4 := fun t => c415 h h1 h3 h2 h22 _x36 t
  exact c13 h h23 h24
theorem c12141 (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c12107 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h9 : ¬ p false 0 4 := fun t => c12132 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 3 6 := fun t => c145 h h10 h2 h4 h7 t h3
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c12134 h t h9 h8 _x12 h0 _x10 _x1 _x20 _x7 h5 h6)
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c12137 h t _x12 _x10 _x1 _x20 _x7 _x29 _x27)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c12140 h t h14 h9 h8 _x12 h0 _x10 _x1 _x20 _x7 _x29 h6)
  have h16 : ¬ p true 0 2 := fun t => c413 h t h2 h1 h15 h3 h14
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p false 1 6 := fun t => c334 h h6 h17 h13 h0 h5 t
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 3 4 := fun t => c861 h h19 h1 h15 t h7 h14
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c732 h h6 h8 h13 t h21 h12
  have h23 : ¬ p false 4 5 := fun t => c650 h h6 h17 h13 t h21 h12
  exact c1274 h _x1 _x7 _x10 h18 h9 h22 h23 _x20
theorem c12142 (_x40 : ¬ p true 4 5) (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h3 : ¬ p false 2 6 := fun t => c724 h h1 _x4 h2 _x17 _x12 t
  have h4 : ¬ p false 1 6 := fun t => c604 h h1 _x4 h2 _x17 h0 t
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c15 h h3 t)
  have h6 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h7 : ¬ p true 3 5 := fun t => c12048 h h5 _x26 _x35 _x12 _x4 t _x31 _x22 _x41 _x28 _x29 _x27
  have h8 : ¬ p true 0 4 := fun t => c489 h _x26 t _x41 h5 _x28 _x31
  have h9 : ¬ p true 1 4 := fun t => c403 h _x26 _x22 t _x41 h5 _x35
  have h10 : ¬ p true 2 4 := fun t => c423 h _x26 _x22 h6 _x41 t _x35
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c1661 h t _x29 _x33 h7 h8 h9 h10 _x40)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c1641 h _x29 _x33 h7 t h8 h9 h10 _x40)
  exact c367 h _x26 h11 h12 h6 _x28 _x35
theorem c12143 (_x38 : ¬ p true 3 5) (_x32 : ¬ p true 1 6) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c1740 h _x29 _x33 t _x38 _x27 _x32 _x36 _x42)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1755 h t _x29 _x33 _x38 _x27 _x32 _x36 _x42)
  exact c33 h h1 _x22 _x28 _x35 _x40 h0
theorem c12144 (_x11 : p false 1 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x26 : p true 0 5) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 2 6 := fun t => c391 h _x26 _x22 _x28 t _x41 _x40
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 2 4 := fun t => c256 h h3 _x4 t _x12 h2 _x11
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c385 h _x26 _x22 _x28 h5 _x41 t
  have h7 : ¬ p true 1 6 := fun t => c423 h _x26 _x22 t _x41 h5 _x35
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c12143 h t h7 h6 h0 _x40 _x33 _x35 _x22 _x28 _x29 _x27)
  have h9 : ¬ p true 3 4 := fun t => c27 h _x26 _x22 _x28 h5 t h8
  have h10 : ¬ p false 3 4 := fun t => c12046 h _x11 h1 t _x26 _x35 _x12 _x4 h8 _x31 _x22 _x41 _x28 _x29 _x27
  exact c16 h h10 h9
theorem c12145 (_x5 : ¬ p false 0 5) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h6 : ¬ p true 2 3 := fun t => c12103 h _x4 _x5 t _x17 _x31 _x1 _x41 _x7 _x29 _x27
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c12142 h t h6 h5 _x4 h0 _x12 _x17 _x31 h1 _x41 h2 _x29 _x27)
  have h8 : ¬ p true 2 6 := fun t => c391 h h5 h1 h2 t _x41 h7
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c252 h h4 _x4 t h3 _x12 h9
  have h11 : ¬ p false 4 5 := fun t => c724 h h4 _x4 t _x17 _x12 h9
  have h12 : ¬ p false 1 6 := fun t => c12144 h t h7 h6 h5 _x4 h0 _x12 _x31 h1 _x41 h2 _x29 _x27
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1324 h _x1 _x7 h10 h12 _x5 _x14 h11 t)
  have h15 : ¬ p true 2 4 := fun t => c423 h h5 h1 h13 _x41 t h0
  have h16 : ¬ p false 2 4 := fun t => c706 h h4 _x4 t _x12 _x17 h14
  exact c13 h h16 h15
theorem c12146 (_x39 : p true 3 6) (_x19 : p false 4 5) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 1 4 := fun t => c849 h _x31 t _x41 _x39 _x33 _x35
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : ¬ p false 5 6 := fun t => c586 h _x6 _x4 h1 _x8 _x17 t
  have h3 : ¬ p false 0 2 := fun t => c82 h _x5 t _x12 _x8 h1 _x19
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h h2 t)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  exact c297 h h5 _x22 _x31 h4 _x39 _x33
theorem c12147 (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 2 6 := fun t => c724 h h4 _x4 h5 _x17 _x12 t
  have h7 : ¬ p false 1 6 := fun t => c604 h h4 _x4 h5 _x17 h3 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h6 t)
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h7 t)
  have h10 : ¬ p true 0 4 := fun t => c409 h t h2 h1 h0 h8 _x41
  have h11 : ¬ p true 0 5 := fun t => c12115 h t _x40 h9 h8 h0 _x33 h1 h2 _x41 _x29
  have h12 : ¬ p true 3 4 := fun t => c851 h h9 h1 h0 _x33 t _x41
  have h13 : ¬ p true 3 6 := fun t => c12146 h t h5 _x33 _x5 _x4 h0 _x12 _x17 h1 h2 _x41 h3 h4
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h15 : ¬ p false 2 4 := fun t => c738 h h4 _x5 h5 t _x12 h14
  have h16 : ¬ p false 1 4 := fun t => c618 h h4 _x5 h5 t h3 h14
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c1168 h _x1 h16 _x10 h7 t h15 _x14 h6)
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h20 : ¬ p true 3 5 := fun t => c855 h h9 h1 t _x33 h17 _x41
  have h21 : ¬ p false 5 6 := fun t => c632 h _x4 h18 _x12 h14 t h5
  have h22 : p true 0 2 := Classical.byContradiction (fun t => c988 h t h10 h11 _x27 _x29 h12 h20 h13)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  exact c405 h h22 h2 h19 _x41 h23 h0
theorem c12148 (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : ¬ p true 3 6 := fun t => c751 h h1 h0 _x33 t h2 _x40
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h3)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h11 : ¬ p false 1 6 := fun t => c12108 h t _x36 _x35 _x4 _x5 _x33 h6 h1 h7 h2 h0 h8 _x27
  have h12 : ¬ p false 2 4 := fun t => c712 h _x5 _x4 t h10 h4 h6
  have h13 : ¬ p false 4 5 := fun t => c724 h h9 _x4 t h6 h5 h10
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c1272 h _x1 _x7 _x10 h11 h12 t h13 _x20)
  have h17 : ¬ p true 0 2 := fun t => c425 h t h7 h14 h2 _x40 _x35
  have h18 : ¬ p true 3 5 := fun t => c747 h h14 h0 _x33 t _x40 h2
  have h19 : ¬ p true 3 4 := fun t => c851 h h14 h1 _x35 _x33 t h2
  have h20 : ¬ p true 0 5 := fun t => c423 h t h7 h14 h2 h15 _x35
  have h21 : ¬ p false 5 6 := fun t => c716 h _x5 _x4 h16 h5 h10 t
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c988 h h17 t h20 _x27 _x29 h19 h18 h3)
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  exact c389 h h22 h7 h0 _x35 h23 h2
theorem c12150 (_x11 : p false 1 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : ¬ p true 3 6 := fun t => c751 h _x31 _x28 _x33 t _x41 _x40
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h1)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : ¬ p false 1 4 := fun t => c592 h _x5 _x4 t _x11 h2 _x17
  have h5 : ¬ p false 5 6 := fun t => c324 h _x5 h0 _x12 h3 _x11 t
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h4 t)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h8 : ¬ p true 3 5 := fun t => c847 h _x31 h6 _x41 _x36 _x33 t
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c3068 h _x26 _x25 _x23 _x29 t h1 h8 _x36 _x40 _x35 h6)
  exact c745 h _x31 _x28 _x33 h9 _x41 h7
theorem c12151 (_x33 : p true 2 3) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c12145 h t _x4 _x14 h3 h2 h1 _x1 h0 _x7 _x29 _x27)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c12147 h t _x33 h4 _x4 _x14 h3 h2 _x10 _x1 h0 _x29 _x27)
  have h9 : ¬ p true 3 6 := fun t => c751 h h1 h7 _x33 t h0 h8
  have h10 : p true 2 6 := Classical.byContradiction (fun t => c12148 h t h8 _x33 h4 _x4 h5 _x10 _x1 _x20 _x7 _x29 _x27)
  have h11 : ¬ p true 0 4 := fun t => c409 h t h6 h1 h5 h10 h0
  have h12 : ¬ p true 0 5 := fun t => c391 h t h6 h7 h10 h0 h8
  have h13 : ¬ p true 0 2 := fun t => c413 h t h6 h1 h8 h0 h10
  have h14 : ¬ p false 1 6 := fun t => c12150 h t h13 h12 h11 h10 h8 _x33 h4 _x4 h5 h3 h2 h1 h0 h7 _x29
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p true 3 5 := fun t => c747 h h15 h7 _x33 t h8 h0
  have h17 : ¬ p true 3 4 := fun t => c861 h h15 h1 h8 t _x33 h10
  exact c988 h h13 h11 h12 _x27 _x29 h17 h16 h9
theorem c12152 (_x42 : p true 5 6) (_x38 : ¬ p true 3 5) (_x23 : p true 0 2) (_x24 : ¬ p true 0 3) (_x25 : ¬ p true 0 4) (_x40 : ¬ p true 4 5) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 2 4 := fun t => c417 h _x23 _x22 _x31 _x42 _x41 t
  have h1 : ¬ p true 1 4 := fun t => c405 h _x23 _x22 t _x41 _x42 _x35
  exact c1661 h _x24 _x29 _x33 _x38 _x25 h1 h0 _x40
theorem c12153 (_x21 : p false 5 6) (_x39 : p true 3 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c724 h _x6 _x4 _x19 _x17 _x12 t
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 0 3 := fun t => c289 h t h2 h4 h3 h1 _x39
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h5)
  have h7 : ¬ p false 1 6 := fun t => c604 h _x6 _x4 _x19 _x17 _x8 t
  have h8 : ¬ p false 1 4 := fun t => c586 h _x6 _x4 t _x8 _x17 _x21
  have h9 : ¬ p false 2 4 := fun t => c670 h _x6 h6 _x12 t _x19 _x21
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c9256 h h7 h9 _x21 _x4 t h0 _x17 _x10 _x6 _x14 _x1)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h12 : ¬ p false 3 4 := fun t => c622 h _x6 h10 _x12 t _x19 _x21
  have h13 : ¬ p true 3 4 := fun t => c841 h h4 h11 t _x39 h1 h3
  exact c16 h h12 h13
theorem c12154 (_x23 : p true 0 2) (_x42 : p true 5 6) (_x39 : p true 3 6) (_x36 : p true 2 6) (_x40 : ¬ p true 4 5) (_x33 : ¬ p true 2 3) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 0 3 := fun t => c289 h t _x22 _x31 _x35 _x36 _x39
  have h1 : ¬ p true 0 4 := fun t => c409 h t _x22 _x31 _x35 _x36 _x41
  have h2 : ¬ p true 3 5 := fun t => c293 h _x23 _x22 _x31 t _x39 _x36
  exact c12152 h _x42 h2 _x23 h0 h1 _x40 _x33 _x35 _x31 _x22 _x41 _x29
theorem c12155 (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h5 : ¬ p false 2 6 := fun t => c724 h h3 _x4 h4 _x17 _x12 t
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c15 h h5 t)
  have h7 : ¬ p true 0 4 := fun t => c409 h t h2 h1 h0 h6 _x41
  have h8 : ¬ p true 0 5 := fun t => c12142 h _x40 _x33 t _x4 h0 _x12 _x17 h1 h2 _x41 _x28 _x29 _x27
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h10 : ¬ p false 5 6 := fun t => c12153 h t _x39 h4 _x4 _x14 _x12 _x17 _x10 _x1 h9 h3
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c12154 h t h11 _x39 h6 _x40 _x33 h0 h1 h2 _x41 _x29
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c82 h _x5 h13 _x12 h9 t h4
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : ¬ p true 3 4 := fun t => c841 h h1 h15 t _x39 h6 h0
  have h17 : ¬ p true 3 5 := fun t => c769 h h15 _x28 h0 t _x39 _x41
  exact c991 h h12 h7 h8 _x27 _x29 _x33 h16 h17
theorem c12156 (_x40 : ¬ p true 4 5) (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p true 0 5 := fun t => c12142 h _x40 _x33 t _x4 h0 _x12 _x17 h1 h2 _x41 _x28 _x29 _x27
  have h7 : ¬ p false 2 6 := fun t => c724 h h4 _x4 h5 _x17 _x12 t
  have h8 : ¬ p false 1 6 := fun t => c604 h h4 _x4 h5 _x17 h3 t
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h10 : ¬ p true 0 4 := fun t => c409 h t h2 h1 h0 h9 _x41
  have h11 : ¬ p true 3 6 := fun t => c12155 h t _x40 _x33 _x5 _x4 _x14 _x12 _x17 _x10 _x1 _x41 _x28 _x29 _x27
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c738 h h4 _x5 h5 t _x12 h12
  have h14 : ¬ p false 1 4 := fun t => c618 h h4 _x5 h5 t h3 h12
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c1168 h _x1 h14 _x10 h8 t h13 _x14 h7)
  have h17 : ¬ p false 5 6 := fun t => c632 h _x4 h16 _x12 h12 t h5
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c417 h t h2 h1 h18 _x41 h15
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c990 h h19 h10 h6 _x27 _x29 _x33 t h11)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c989 h h19 h10 h6 _x27 _x29 _x33 t h11)
  exact c783 h h1 _x28 h9 _x41 h20 h21
theorem c12157 (_x11 : p false 1 6) (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : ¬ p false 1 4 := fun t => c252 h h1 _x4 t h0 _x12 h2
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h5 : ¬ p false 2 4 := fun t => c256 h h1 _x4 t _x12 h0 _x11
  have h6 : ¬ p false 0 2 := fun t => c338 h _x5 t h2 _x11 h0 _x17
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c13 h h5 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h9 : ¬ p true 1 6 := fun t => c425 h h8 _x22 t _x41 _x40 _x35
  have h10 : ¬ p true 5 6 := fun t => c417 h h8 _x22 _x31 t _x41 h7
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c12143 h t h9 h10 _x36 _x40 _x33 _x35 _x22 _x28 _x29 _x27)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : ¬ p true 3 4 := fun t => c53 h h8 _x22 h4 t h11 _x35
  have h14 : ¬ p false 3 4 := fun t => c716 h _x5 _x4 t _x12 h2 h12
  exact c16 h h14 h13
theorem c12158 (_x39 : p true 3 6) (_x25 : ¬ p true 0 4) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c425 h t _x22 _x32 _x41 _x40 _x35
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 3 4 := fun t => c771 h _x32 _x28 _x35 _x40 t _x39
  have h3 : ¬ p true 3 5 := fun t => c769 h _x30 _x28 _x35 t _x39 _x41
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : p true 0 5 := Classical.byContradiction (fun t => c991 h h0 _x25 t _x27 _x29 _x33 h2 h3)
  have h6 : ¬ p false 2 4 := fun t => c736 h h1 _x5 _x17 h4 t _x15
  have h7 : ¬ p true 2 4 := fun t => c423 h h5 _x22 _x32 _x41 t _x35
  exact c13 h h6 h7
theorem c12159 (_x42 : p true 5 6) (_x32 : p true 1 6) (_x30 : p true 1 4) (_x15 : p false 2 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x17 : p false 3 5) (_x31 : p true 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c425 h t _x22 _x32 _x41 _x40 _x35
  have h1 : ¬ p true 0 4 := fun t => c389 h t _x22 _x28 _x35 _x42 _x41
  have h2 : ¬ p true 3 6 := fun t => c12158 h t h1 _x32 _x30 _x15 _x40 _x33 _x5 _x35 _x17 _x22 _x41 _x28 _x29 _x27
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c712 h _x5 _x4 t _x15 h3 _x17
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c13 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c423 h t _x22 _x32 _x41 h5 _x35
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c990 h h0 h1 h6 _x27 _x29 _x33 t h2)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c989 h h0 h1 h6 _x27 _x29 _x33 t h2)
  exact c12064 h _x42 h7 _x30 _x32 h8 _x31 _x22 _x41 _x28 _x27
theorem c12160 (_x36 : ¬ p true 2 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x5 : p false 0 5) (_x4 : p false 0 4) (_x35 : p true 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 1 4 := fun t => c252 h h7 _x4 t h6 h0 h8
  have h10 : ¬ p false 4 5 := fun t => c724 h h7 _x4 t h1 h0 h8
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : ¬ p false 1 6 := fun t => c12157 h t _x36 _x40 _x33 _x5 _x4 _x35 h0 h1 h2 h3 h4 h5 _x29 _x27
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c425 h t h3 h13 h4 _x40 _x35
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : ¬ p true 5 6 := fun t => c12159 h t h13 h11 h8 _x40 _x33 _x5 _x4 _x35 h1 h2 h3 h4 h5 _x29 _x27
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h18 : ¬ p false 2 4 := fun t => c706 h h7 _x4 t h0 h1 h17
  exact c11945 h h17 h15 _x10 h10 h0 _x20 h8 _x4 _x1 _x7 h18 _x5
theorem c12162 (_x39 : p true 3 6) (_x34 : p true 2 4) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x40 : p true 4 5) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 4 := fun t => c779 h _x31 _x28 _x36 _x39 t _x40
  have h1 : ¬ p true 3 5 := fun t => c763 h _x31 _x28 _x34 _x41 _x39 t
  exact c3051 h _x26 _x25 _x23 h0 _x33 _x31 h1 _x34 _x29 _x36 _x40
theorem c12163 (_x39 : ¬ p true 3 6) (_x23 : ¬ p true 0 2) (_x26 : ¬ p true 0 5) (_x25 : ¬ p true 0 4) (_x36 : p true 2 6) (_x33 : ¬ p true 2 3) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c990 h _x23 _x25 _x26 _x27 _x29 _x33 t _x39)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c989 h _x23 _x25 _x26 _x27 _x29 _x33 t _x39)
  exact c783 h _x31 _x28 _x36 _x41 h0 h1
theorem c12164 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x10 : ¬ p false 1 5) (_x1 : ¬ p false 0 1) (_x20 : ¬ p false 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12141 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c12092 h t _x10 _x1 _x20 _x7 _x29 _x27)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c12145 h t _x4 _x14 h1 h2 h3 _x1 h5 _x7 _x29 _x27)
  have h9 : ¬ p true 2 3 := fun t => c12151 h t _x4 _x14 _x10 _x1 _x20 _x7 _x29 _x27
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c12156 h t h9 h8 _x4 _x14 h1 h2 _x10 _x1 h5 h6 _x29 _x27)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c12160 h t h10 h9 h8 _x4 h0 _x10 _x1 _x20 _x7 _x29 _x27)
  have h12 : ¬ p true 0 4 := fun t => c409 h t h4 h3 h0 h11 h5
  have h13 : ¬ p true 0 5 := fun t => c391 h t h4 h6 h11 h5 h10
  have h14 : ¬ p true 0 2 := fun t => c413 h t h4 h3 h10 h5 h11
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h14)
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c12163 h t h14 h13 h12 h11 h9 h3 h5 h6 _x29 _x27)
  have h17 : ¬ p true 3 4 := fun t => c779 h h3 h6 h11 h16 t h10
  have h18 : ¬ p true 2 4 := fun t => c12162 h h16 t h14 h13 h12 h11 h10 h9 h3 h5 h6 _x29
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c991 h h14 h12 h13 _x27 _x29 h9 h17 t)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h21 : ¬ p true 1 4 := fun t => c769 h t h6 h0 h19 h16 h5
  have h22 : ¬ p false 1 4 := fun t => c90 h h8 h15 h20 t h7 h2
  exact c9 h h22 h21
theorem c12165 (_x19 : p false 4 5) (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x25 : p true 0 4) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x31 : p true 1 5) (_x41 : p true 4 6) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h3 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p false 1 4 := fun t => c800 h t h3 _x12 h2 h1 _x19
  have h6 : ¬ p false 0 5 := fun t => c740 h h4 t _x19 h0 _x12 h2
  have h7 : ¬ p false 0 2 := fun t => c622 h h4 t _x12 h0 _x19 h1
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h11 : ¬ p true 0 3 := fun t => c121 h _x25 t _x33 _x35 _x31 h8
  have h12 : ¬ p true 3 5 := fun t => c89 h _x25 h10 _x33 t _x31 h8
  have h13 : ¬ p true 1 6 := fun t => c487 h h9 _x25 _x41 t _x28 _x35
  exact c1750 h h11 _x29 _x37 h12 _x27 h13 _x36 _x42
theorem c12166 (_x33 : p true 2 3) (_x4 : ¬ p false 0 4) (_x35 : p true 2 5) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x10 : ¬ p false 1 5) (_x22 : p true 0 1) (_x41 : p true 4 6) (_x7 : ¬ p false 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h2 : ¬ p true 5 6 := fun t => c389 h h1 _x22 h0 _x35 t _x41
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h5 : ¬ p true 2 6 := fun t => c409 h h1 _x22 h4 _x35 t _x41
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 3 := Classical.byContradiction (fun t => c8 h t _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 3 4 := fun t => c59 h h1 _x22 h4 _x35 _x33 t
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c12165 h t h9 _x33 h2 h5 h1 _x35 _x12 h4 _x41 h0 _x29 _x27
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c117 h h1 t _x33 h0 h4 h12
  have h14 : ¬ p true 3 5 := fun t => c25 h h1 _x22 h0 _x33 t h12
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c1750 h h13 _x29 h9 h14 _x27 t h5 h2)
  have h16 : ¬ p true 0 2 := fun t => c425 h t _x22 h15 _x41 h12 _x35
  have h17 : ¬ p true 0 5 := fun t => c487 h t h1 _x41 h15 h0 _x35
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c6874 h _x12 h18 _x4 _x7 h7 t h19 _x10 h10 h6 h11 h3)
  exact c634 h h8 h18 h20 h10 _x17 h3
theorem c12167 (_x38 : p true 3 5) (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c27 h _x26 _x22 _x28 _x34 t _x38
  have h1 : ¬ p true 0 3 := fun t => c49 h t _x22 _x30 _x34 _x35 _x38
  exact c1760 h h1 _x29 _x33 h0 _x27 _x32 _x36 _x42
theorem c12168 (_x34 : p true 2 4) (_x32 : ¬ p true 1 6) (_x27 : ¬ p true 0 6) (_x26 : p true 0 5) (_x30 : p true 1 4) (_x33 : ¬ p true 2 3) (_x42 : ¬ p true 5 6) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x29 : ¬ p true 1 3) : False := by
  have h0 : ¬ p true 3 5 := fun t => c12167 h t _x34 _x32 _x26 _x30 _x33 _x42 _x36 _x35 _x22 _x28 _x29 _x27
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c1755 h t _x29 _x33 h0 _x27 _x32 _x36 _x42)
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c1740 h _x29 _x33 t h0 _x27 _x32 _x36 _x42)
  exact c123 h _x26 h1 h2 _x30 _x28 _x35
end A5.SevenCert
