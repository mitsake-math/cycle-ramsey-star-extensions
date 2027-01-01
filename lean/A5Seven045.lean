import A5Seven044
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c9931 (_x19 : p false 4 5) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x35 : p true 2 5) (_x2 : p false 0 2) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c660 h _x4 _x2 t _x18 _x17 _x19
  have h1 : ¬ p false 0 6 := fun t => c626 h t _x2 _x12 _x17 _x19 _x20
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  exact c399 h h3 _x22 _x30 _x40 _x35 h2
theorem c9932 (_x7 : p false 1 2) (_x4 : p false 0 4) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p false 4 5 := fun t => c9931 h t _x4 _x12 h2 _x2 h1 h0 _x17 _x18 _x40 _x20
  have h4 : ¬ p false 5 6 := fun t => c628 h _x4 _x2 _x12 _x17 t _x20
  have h5 : ¬ p false 1 6 := fun t => c236 h _x4 _x3 _x12 _x7 t _x20
  have h6 : ¬ p false 1 3 := fun t => c192 h _x4 _x2 _x7 t _x18 _x20
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c1319 h _x1 h6 _x9 h5 t _x14 h3 h4)
  have h9 : ¬ p false 2 6 := fun t => c726 h h8 _x4 _x20 t _x12 _x17
  have h10 : ¬ p false 2 4 := fun t => c642 h h8 _x2 t _x20 _x18 _x17
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h9 t)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c13 h h10 t)
  exact c419 h _x26 h0 h7 h11 h12 _x40
theorem c9933 (_x4 : p false 0 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9926 h t _x14 _x1 _x39 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h5 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9924 h t _x1 _x39 _x26 _x29)
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c9925 h t h8 h7 h6 h4 h3 h2 _x26 _x29)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c628 h _x4 h7 h1 h2 t h13
  have h15 : ¬ p false 1 2 := fun t => c9932 h t _x4 h1 _x14 h7 h5 h4 _x1 h2 h10 h11 h13 _x26
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h h15 t)
  have h17 : ¬ p false 3 4 := fun t => c9930 h h15 t _x4 h1 h9 _x14 h7 h5 h4 _x1 h2 h10 h11 h13 _x26
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h19 : ¬ p true 2 6 := fun t => c789 h _x29 h16 t h9 h11 h18
  have h20 : ¬ p true 0 6 := fun t => c503 h t h3 _x29 h18 h11 h9
  have h21 : ¬ p true 2 4 := fun t => c39 h _x26 h3 _x29 h18 t h8
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h20)
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  exact c5367 h h5 h10 h1 h15 h14 _x4 h4 h22 h24 h13 h23
theorem c9934 (_x13 : p false 2 4) (_x5 : ¬ p false 0 5) (_x19 : ¬ p false 4 5) (_x16 : p false 3 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x12 : p false 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c644 h _x3 _x2 _x13 _x20 t _x17
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c5364 h _x14 t _x1 _x19 _x9 _x13 _x20 _x6 h0 _x7 _x12)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c1324 h _x1 _x7 _x9 t _x5 _x14 _x19 h0)
  exact c214 h _x6 _x2 _x13 _x16 h1 h2
theorem c9935 (_x7 : ¬ p false 1 2) (_x25 : p true 0 4) (_x33 : ¬ p true 2 3) (_x14 : ¬ p false 2 5) (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c9925 h t h3 _x2 h2 _x3 h1 _x17 _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 0 3 := fun t => c109 h _x25 t _x29 h8 h3 h5
  have h10 : ¬ p true 2 6 := fun t => c393 h _x25 h1 h8 t h4 h5
  have h11 : ¬ p true 0 6 := fun t => c467 h t _x25 h2 h8 h3 h4
  have h12 : ¬ p true 3 4 := fun t => c139 h _x26 _x25 t _x29 h8 h3
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h11)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h16 : ¬ p false 4 5 := fun t => c664 h _x3 _x2 h13 h7 t _x17
  have h17 : ¬ p false 0 5 := fun t => c662 h t _x2 h13 h7 h15 _x17
  have h18 : ¬ p false 2 4 := fun t => c9934 h t h17 h16 h15 h14 _x7 h0 _x14 _x2 _x9 _x3 _x1 _x17 h7
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c43 h _x25 h1 _x29 t h3 h19
  exact c6896 h h4 h20 _x33 h10 h9 h6 h19 _x25 h8 h3 h2 h1 h12
theorem c9936 (_x37 : ¬ p true 3 4) (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h2 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9924 h t _x1 _x39 _x26 _x29)
  have h4 : ¬ p true 2 3 := fun t => c9926 h t _x14 _x1 _x39 _x26 _x29
  have h5 : ¬ p false 0 4 := fun t => c9933 h t _x14 _x1 _x39 _x26 _x29
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c4 h h5 t)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c9935 h t h6 h4 _x14 h3 h2 h1 _x1 h0 _x26 _x29)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h2 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c9925 h t h10 h3 h9 h1 h8 h0 _x26 _x29)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h17 : ¬ p false 1 6 := fun t => c200 h h1 h3 h7 t h15 h16
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c457 h h6 t h10 h11 h18 h9
  have h20 : ¬ p true 2 4 := fun t => c427 h h6 h8 h18 h11 h10 t
  have h21 : ¬ p true 0 3 := fun t => c561 h h6 t _x29 h18 h11 h13
  have h22 : ¬ p true 2 6 := fun t => c473 h _x26 h6 h9 h18 t h10
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h25 : ¬ p false 0 5 := fun t => c642 h t h3 h23 h15 h12 h0
  have h26 : ¬ p false 5 6 := fun t => c644 h h1 h3 h23 h15 t h0
  have h27 : ¬ p false 4 5 := fun t => c664 h h1 h3 h24 h15 t h0
  have h28 : p false 1 3 := Classical.byContradiction (fun t => c1319 h _x1 t h2 h17 h25 _x14 h27 h26)
  have h29 : ¬ p false 0 6 := fun t => c190 h t h3 h7 h28 h16 h15
  have h30 : p true 0 6 := Classical.byContradiction (fun t => c6 h h29 t)
  have h31 : ¬ p true 1 2 := fun t => c467 h h30 h6 h9 t h10 h11
  have h32 : ¬ p true 3 5 := fun t => c587 h h30 h6 h9 _x29 t h11
  exact c1453 h h19 h31 h20 h22 h21 _x37 h32 _x39
theorem c9937 (_x14 : ¬ p false 2 5) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9924 h t _x1 _x39 _x26 _x29)
  have h1 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c9925 h t h8 h0 h2 h3 h4 h5 _x26 _x29)
  have h10 : ¬ p true 2 3 := fun t => c9926 h t _x14 _x1 _x39 _x26 _x29
  have h11 : ¬ p false 0 4 := fun t => c9933 h t _x14 _x1 _x39 _x26 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c9936 h t _x14 _x1 _x39 _x26 _x29)
  have h14 : ¬ p true 1 2 := fun t => c139 h _x26 h12 h13 _x29 t h8
  have h15 : ¬ p true 0 2 := fun t => c41 h t h4 _x29 h13 h6 h8
  have h16 : ¬ p true 0 6 := fun t => c503 h t h4 _x29 h13 h6 h9
  have h17 : ¬ p true 1 6 := fun t => c597 h _x26 h12 h13 _x29 t h9
  have h18 : ¬ p true 2 4 := fun t => c39 h _x26 h4 _x29 h13 t h8
  exact c1611 h h15 h14 h10 h18 h16 h17 _x39 h7
theorem c9938 (_x33 : p true 2 3) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9924 h t _x1 _x39 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c9937 h t _x1 _x39 _x26 _x29)
  have h6 : ¬ p false 0 4 := fun t => c648 h t h0 h5 h1 h2 h4
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h13 : ¬ p true 2 4 := fun t => c35 h _x26 h11 _x29 _x33 t h12
  have h14 : ¬ p true 2 5 := fun t => c37 h h7 h11 _x29 _x33 t h12
  have h15 : ¬ p true 0 2 := fun t => c83 h _x26 t _x33 _x29 h9 h12
  have h16 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h17 : ¬ p false 0 6 := fun t => c690 h t h10 h1 h5 h16 h4
  have h18 : ¬ p false 5 6 := fun t => c644 h h10 h0 h16 h4 t h1
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h17 t)
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : ¬ p true 3 4 := fun t => c503 h h19 h11 _x29 t h12 h20
  have h22 : ¬ p true 0 3 := fun t => c551 h h19 t _x29 h9 h12 h20
  have h23 : ¬ p true 3 5 := fun t => c587 h h19 h7 h9 _x29 t h20
  have h24 : ¬ p true 2 6 := fun t => c253 h h19 h7 h9 _x29 _x33 t
  exact c1443 h h15 h13 h14 h24 h22 h21 h23 _x39
theorem c9939 (_x11 : ¬ p false 1 6) (_x36 : ¬ p true 2 6) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x16 : ¬ p false 3 4) (_x21 : p false 5 6) (_x12 : p false 2 3) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) : False := by
  have h0 : p false 1 3 := Classical.byContradiction (fun t => c8033 h _x4 _x1 _x17 t _x7 _x14 _x12 _x3 _x21 _x11 _x6 _x16)
  exact c5050 h _x17 _x11 _x6 _x3 _x12 _x14 h0 _x21 _x36
theorem c9941 (_x11 : p false 1 6) (_x7 : ¬ p false 1 2) (_x16 : ¬ p false 3 4) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c332 h _x3 _x2 _x14 t _x11 _x18
  have h1 : ¬ p false 1 3 := fun t => c336 h _x3 _x2 _x14 _x21 _x11 t
  exact c1286 h _x1 _x7 h1 h0 _x4 _x13 _x16 _x19
theorem c9942 (_x7 : ¬ p false 1 2) (_x13 : ¬ p false 2 4) (_x21 : p false 5 6) (_x4 : ¬ p false 0 4) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x3 : p false 0 3) (_x1 : ¬ p false 0 1) (_x18 : p false 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : ¬ p false 3 4 := fun t => c656 h _x3 _x2 _x14 _x21 h1 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h h2 t)
  have h4 : ¬ p false 4 5 := fun t => c652 h _x3 _x2 _x14 t h1 _x18
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p false 1 6 := fun t => c9941 h t _x7 h2 _x13 _x21 _x4 h4 _x14 _x2 _x3 _x1 _x18
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 1 5 := Classical.byContradiction (fun t => c1276 h _x1 _x7 t h6 _x4 _x13 h2 h4)
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c1281 h _x1 _x7 t h6 _x4 _x13 h2 h4)
  have h10 : ¬ p true 0 6 := fun t => c621 h t _x26 h5 h3 _x29 h7
  have h11 : ¬ p false 0 6 := fun t => c330 h t _x2 _x14 h8 h9 _x18
  exact c6 h h11 h10
theorem c9943 (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9938 h t _x1 _x39 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9924 h t _x1 _x39 _x26 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9937 h t _x1 _x39 _x26 _x29)
  have h8 : ¬ p false 0 4 := fun t => c648 h t h2 h7 h3 h4 h6
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h12 : ¬ p false 2 4 := fun t => c644 h h10 h2 t h6 _x21 h3
  have h13 : ¬ p false 3 4 := fun t => c656 h h10 h2 h7 _x21 h6 t
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c9942 h t h12 _x21 h8 h7 h2 h10 _x1 h4 _x26 _x29)
  have h16 : ¬ p false 1 5 := fun t => c316 h h10 h2 h15 t _x21 h4
  have h17 : ¬ p false 1 6 := fun t => c320 h h10 h2 h15 t _x21 h3
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p false 0 6 := fun t => c8028 h h15 h7 h1 h10 h17 t h13 h4 h9 h18 _x26 _x29 h3
  have h21 : ¬ p true 0 6 := fun t => c621 h t _x26 h11 h14 _x29 h19
  exact c6 h h20 h21
theorem c9944 (_x27 : p true 0 6) (_x23 : ¬ p true 0 2) (_x28 : p true 1 2) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 6 := fun t => c393 h _x25 _x22 _x28 t _x42 _x40
  have h1 : ¬ p true 3 4 := fun t => c503 h _x27 _x22 _x29 t _x40 _x42
  have h2 : ¬ p true 2 4 := fun t => c383 h _x27 _x22 _x28 t _x40 _x42
  have h3 : ¬ p true 2 5 := fun t => c467 h _x27 _x25 _x30 _x28 t _x42
  have h4 : ¬ p true 0 3 := fun t => c551 h _x27 t _x29 _x30 _x40 _x42
  have h5 : ¬ p true 3 5 := fun t => c587 h _x27 _x25 _x30 _x29 t _x42
  exact c1443 h _x23 h2 h3 h0 h4 h1 h5 _x39
theorem c9945 (_x7 : ¬ p false 1 2) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c9943 h t _x1 _x39 _x26 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9924 h t _x1 _x39 _x26 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c9937 h t _x1 _x39 _x26 _x29)
  have h8 : ¬ p false 0 4 := fun t => c648 h t h2 h7 h3 h4 h6
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h11 : ¬ p false 4 5 := fun t => c652 h h10 h2 h7 t h6 h4
  have h12 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h16 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h17 : ¬ p true 2 6 := fun t => c393 h h9 h14 h16 t h1 h15
  have h18 : ¬ p true 0 2 := fun t => c9922 h h16 h17 h1 h9 h7 t h13 h10 h3 _x26 _x29
  have h19 : ¬ p true 0 6 := fun t => c9944 h t h18 h16 h1 h9 h13 h14 _x39 h15 _x29
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h19)
  have h21 : ¬ p false 3 4 := fun t => c646 h h20 h2 h7 h3 t h6
  have h22 : ¬ p false 2 4 := fun t => c690 h h20 h10 h3 h7 t h6
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h21 t)
  have h24 : ¬ p true 1 6 := fun t => c597 h _x26 h9 h23 _x29 t h1
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h24)
  have h26 : ¬ p false 1 5 := fun t => c332 h h10 h2 h7 t h25 h4
  have h27 : ¬ p false 1 3 := fun t => c334 h h20 h2 h7 h3 t h25
  exact c1286 h _x1 _x7 h27 h26 h8 h22 h21 h11
theorem c9946 (_x35 : p true 2 5) (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c467 h _x27 _x25 _x30 t _x35 _x42
  have h1 : ¬ p true 0 2 := fun t => c457 h _x25 t _x35 _x42 _x32 _x30
  exact c8047 h h1 h0 _x24 _x36 _x37 _x27 _x38 _x32 _x39 _x26 _x30
theorem c9947 (_x34 : ¬ p true 2 4) (_x35 : ¬ p true 2 5) (_x36 : ¬ p true 2 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x30 : p true 1 4) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c1443 h t _x34 _x35 _x36 _x24 _x37 _x38 _x39)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c1438 h t _x34 _x35 _x36 _x24 _x37 _x38 _x39)
  exact c431 h _x27 h0 h1 _x30 _x40 _x42
theorem c9948 (_x36 : ¬ p true 2 6) (_x32 : p true 1 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x31 : p true 1 5) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x14 : p false 2 5) (_x2 : p false 0 2) (_x30 : p true 1 4) (_x3 : p false 0 3) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : ¬ p false 0 4 := fun t => c648 h t _x2 _x14 _x17 h1 _x20
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c9946 h t _x36 _x32 _x38 _x24 _x37 _x27 _x42 h3 _x30 _x39 _x26
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c9947 h t h4 _x36 _x38 _x24 _x37 _x27 _x42 _x30 _x39 _x40)
  have h6 : ¬ p true 1 2 := fun t => c9896 h h0 h5 _x14 t _x2 _x3 _x22 _x17 _x40 _x20
  have h7 : ¬ p true 0 2 := fun t => c447 h _x27 t h5 _x40 _x31 _x32
  exact c1448 h h7 h6 h4 _x36 _x24 _x37 _x38 _x39
theorem c9949 (_x13 : p false 2 4) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9945 h t _x1 _x39 _x26 _x29)
  have h1 : ¬ p false 5 6 := fun t => c9943 h t _x1 _x39 _x26 _x29
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9924 h t _x1 _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c9937 h t _x1 _x39 _x26 _x29)
  have h9 : ¬ p false 0 4 := fun t => c648 h t h3 h8 h4 h5 h7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h16 : ¬ p false 0 6 := fun t => c690 h t h13 h4 h8 _x13 h7
  have h17 : ¬ p false 1 5 := fun t => c762 h t h0 _x13 h7 h5 h4
  have h18 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h20 : ¬ p true 3 4 := fun t => c503 h h18 h14 _x29 t h15 h2
  have h21 : ¬ p true 0 3 := fun t => c551 h h18 t _x29 h12 h15 h2
  have h22 : ¬ p true 3 5 := fun t => c587 h h18 h10 h12 _x29 t h2
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  have h24 : ¬ p false 1 6 := fun t => c200 h h13 h3 h0 t h7 h23
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h24 t)
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c9948 h t h25 h22 h21 h20 h19 h18 h2 h8 h3 h12 h13 h14 h4 _x39 h15 h7 _x26)
  have h27 : ¬ p true 0 2 := fun t => c459 h _x26 t h26 h25 h12 h15
  have h28 : ¬ p true 2 5 := fun t => c421 h h10 h14 h25 h26 t h15
  have h29 : ¬ p true 1 2 := fun t => c469 h _x26 h10 h12 t h26 h2
  have h30 : ¬ p true 2 4 := fun t => c419 h _x26 h14 h25 h26 t h15
  exact c1458 h h27 h29 h30 h28 h21 h20 h22 _x39
theorem c9950 (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9945 h t _x1 _x39 _x26 _x29)
  have h1 : ¬ p true 2 3 := fun t => c9938 h t _x1 _x39 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9924 h t _x1 _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c9937 h t _x1 _x39 _x26 _x29)
  have h9 : ¬ p false 0 4 := fun t => c648 h t h3 h8 h4 h5 h7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h12 : ¬ p false 3 4 := fun t => c646 h _x6 h3 h8 h4 t h7
  have h13 : ¬ p false 1 5 := fun t => c314 h _x6 h3 h0 t h4 h5
  have h14 : ¬ p false 1 6 := fun t => c364 h _x6 h11 h4 h8 h0 t
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  exact c8028 h h0 h8 h2 h11 h14 _x6 h12 h5 h10 h15 _x26 _x29 h4
theorem c9951 (_x1 : ¬ p false 0 1) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c9860 h t _x1 _x39 _x26 _x29)
  have h7 : ¬ p false 1 4 := fun t => c9898 h t _x1 _x39 _x26 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c9924 h t _x1 _x39 _x26 _x29)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c9937 h t _x1 _x39 _x26 _x29)
  have h11 : ¬ p false 0 4 := fun t => c648 h t h9 h10 h0 h1 h4
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p false 5 6 := fun t => c9943 h t _x1 _x39 _x26 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c9945 h t _x1 _x39 _x26 _x29)
  have h16 : ¬ p false 2 4 := fun t => c9949 h t _x1 _x39 _x26 _x29
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c397 h _x26 h5 h8 h17 t h14
  have h19 : ¬ p false 0 6 := fun t => c9950 h t _x1 _x39 _x26 _x29
  have h20 : p true 0 6 := Classical.byContradiction (fun t => c6 h h19 t)
  have h21 : ¬ p true 3 4 := fun t => c503 h h20 h5 _x29 t h2 h14
  have h22 : ¬ p true 0 3 := fun t => c551 h h20 t _x29 h8 h2 h14
  have h23 : ¬ p true 3 5 := fun t => c587 h h20 h12 h8 _x29 t h14
  have h24 : ¬ p true 2 5 := fun t => c395 h h20 h5 h8 h17 t h14
  have h25 : ¬ p true 1 2 := fun t => c383 h h20 h5 t h17 h2 h14
  have h26 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h21)
  have h27 : p true 0 2 := Classical.byContradiction (fun t => c1448 h t h25 h24 h18 h22 h21 h23 _x39)
  have h28 : ¬ p false 1 6 := fun t => c200 h h6 h9 h15 t h4 h26
  have h29 : ¬ p true 1 6 := fun t => c429 h h27 h5 t h14 h2 h17
  exact c11 h h28 h29
theorem c9952 (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 1 4 := fun t => c105 h h5 h7 _x35 h6 t _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c522 h t h2 h9 h1 h3 h4
  have h11 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h12 : ¬ p true 0 4 := fun t => c109 h t h5 _x29 h11 _x35 h6
  have h13 : ¬ p true 3 4 := fun t => c71 h _x26 h7 h11 _x29 t h6
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : ¬ p false 1 5 := fun t => c528 h h14 h2 t h4 h3 h1
  have h17 : ¬ p false 1 3 := fun t => c508 h h14 h2 t h4 _x21 h1
  have h18 : ¬ p false 0 6 := fun t => c514 h t h2 h9 h15 h4 _x21
  have h19 : ¬ p false 1 6 := fun t => c546 h h14 h2 t _x21 h4 h15
  exact c874 h _x2 _x3 h10 h18 _x7 h17 h16 h19
theorem c9953 (_x27 : ¬ p true 0 6) (_x12 : ¬ p false 2 3) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p true 1 4 := fun t => c105 h h8 _x23 h7 h9 t _x29
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h10)
  have h12 : ¬ p false 0 5 := fun t => c522 h t h4 h11 h3 h5 h6
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : ¬ p false 4 5 := fun t => c518 h h13 h4 h11 t h6 h5
  have h15 : ¬ p false 3 4 := fun t => c514 h h13 h4 h11 t h6 h1
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 0 1 := fun t => c41 h _x23 t _x29 h16 h9 h7
  have h18 : ¬ p true 1 2 := fun t => c71 h _x26 _x23 t _x29 h16 h9
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c1398 h h17 h18 h10 t _x27 _x39 h2 _x42)
  have h20 : ¬ p true 0 4 := fun t => c85 h t _x23 h0 _x29 h19 h9
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : ¬ p false 1 5 := fun t => c528 h h21 h4 t h6 h5 h3
  have h23 : ¬ p false 1 3 := fun t => c508 h h21 h4 t h6 h1 h3
  exact c1686 h _x3 h23 _x12 h15 h12 h22 _x14 h14
theorem c9954 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x7 : p false 1 2) (_x21 : p false 5 6) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x1 : p false 0 1) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c514 h t _x1 _x9 _x16 _x17 _x21
  have h1 : ¬ p false 0 4 := fun t => c546 h t _x1 _x11 _x21 _x17 _x16
  have h2 : ¬ p false 2 6 := fun t => c786 h _x9 _x7 t _x21 _x17 _x16
  have h3 : ¬ p false 2 4 := fun t => c754 h _x11 _x7 t _x16 _x17 _x21
  exact c912 h _x3 h1 _x5 h0 _x12 h3 _x14 h2
theorem c9955 (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 1 4 := fun t => c105 h h6 h8 h5 h7 t _x29
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : ¬ p false 0 5 := fun t => c522 h t h2 h10 h1 h3 h4
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c9952 h t h12 _x2 _x3 h5 _x39 _x26 _x29)
  have h14 : ¬ p false 2 3 := fun t => c748 h h10 h13 t h4 h12 h1
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c9953 h t h14 _x42 h8 _x3 _x14 _x39 _x26 _x29)
  have h17 : ¬ p true 1 6 := fun t => c377 h h16 _x26 h5 h15 _x29 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c9954 h t h18 h14 h13 h12 h11 h10 _x3 _x14 h2 h4
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p true 0 1 := fun t => c41 h h8 t _x29 h20 h7 h5
  have h22 : ¬ p true 1 2 := fun t => c71 h _x26 h8 t _x29 h20 h7
  have h23 : ¬ p true 2 6 := fun t => c687 h h16 h6 h20 h7 h5 t
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h23)
  have h25 : p true 1 5 := Classical.byContradiction (fun t => c1397 h h21 h22 h9 t h23 _x39 h0 _x42)
  have h26 : ¬ p false 4 5 := fun t => c780 h h10 h13 h24 h3 h4 t
  have h27 : ¬ p true 0 4 := fun t => c85 h t h8 h15 _x29 h25 h7
  have h28 : ¬ p true 2 4 := fun t => c95 h _x26 h8 t h20 _x29 h25
  have h29 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h27)
  have h30 : ¬ p false 1 5 := fun t => c8462 h _x39 h9 h23 h24 h27 _x42 h8 h17 h20 h28 t _x29
  have h31 : ¬ p false 1 3 := fun t => c508 h h29 h2 t h4 h12 h1
  exact c1686 h _x3 h31 h14 h19 h11 h30 _x14 h26
theorem c9956 (_x28 : p true 1 2) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c337 h _x24 _x23 _x35 _x42 t _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : ¬ p true 1 4 := fun t => c105 h _x24 _x23 _x35 h1 t _x29
  have h3 : ¬ p true 2 4 := fun t => c107 h _x26 _x24 _x29 _x28 t h1
  have h4 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 _x28 _x35 h1
  have h5 : ¬ p true 2 6 := fun t => c349 h _x26 _x24 _x29 _x28 t _x42
  have h6 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h1
  exact c9676 h h5 _x24 h0 h3 h4 h6 _x28 _x35 h2 _x39 _x29
theorem c9957 (_x6 : p false 0 6) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x24 : p true 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p false 2 4 := fun t => c146 h _x6 h0 _x7 t _x16 h2
  have h7 : ¬ p false 1 5 := fun t => c526 h _x6 h0 t h1 _x16 h5
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c13 h h6 t)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  exact c97 h _x24 _x23 h8 h3 h9 _x29
theorem c9958 (_x4 : p false 0 4) (_x27 : p true 0 6) (_x7 : p false 1 2) (_x42 : p true 5 6) (_x23 : p true 0 2) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 3 := fun t => c144 h _x4 _x1 _x7 t _x18 _x20
  have h1 : ¬ p false 1 5 := fun t => c528 h _x4 _x1 t _x17 _x18 _x20
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h0 t)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  exact c323 h _x27 _x23 h2 _x29 h3 _x42
theorem c9959 (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x6 : ¬ p false 0 6) (_x16 : p false 3 4) (_x7 : p false 1 2) (_x11 : p false 1 6) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 5 6 := fun t => c754 h _x11 _x7 _x13 _x16 _x17 t
  have h1 : ¬ p false 1 5 := fun t => c762 h t _x7 _x13 _x20 _x18 _x17
  have h2 : ¬ p false 4 5 := fun t => c758 h _x11 _x7 _x13 t _x17 _x18
  exact c1064 h _x2 _x3 _x4 _x6 h1 _x14 h2 h0
theorem c9960 (_x37 : ¬ p true 3 4) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c9955 h t _x2 _x3 _x14 _x39 _x26 _x29)
  have h4 : ¬ p true 1 2 := fun t => c9956 h t h3 h2 h1 h0 _x39 _x26 _x29
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : ¬ p true 1 6 := fun t => c337 h h1 h2 h0 h3 t _x29
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 1 4 := fun t => c105 h h1 h2 h0 h8 t _x29
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h16 : ¬ p false 0 6 := fun t => c9957 h t h15 h5 h2 h1 _x39 _x26 _x29
  have h17 : p true 0 6 := Classical.byContradiction (fun t => c6 h h16 t)
  have h18 : ¬ p false 0 4 := fun t => c9958 h t h17 h5 h3 h2 h10 h11 h12 h14 _x29
  have h19 : ¬ p false 2 4 := fun t => c9959 h t h18 h16 h15 h5 h7 _x2 _x3 _x14 h11 h12 h14
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 2 3 := fun t => c671 h h17 h1 t h20 h8 h3
  have h22 : ¬ p true 1 5 := fun t => c97 h h1 h2 h20 h8 t _x29
  have h23 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h21)
  have h24 : p true 3 5 := Classical.byContradiction (fun t => c1237 h h4 h9 h22 h6 h21 _x37 t _x39)
  exact c5792 h h23 _x29 h24 h2
theorem c9961 (_x27 : ¬ p true 0 6) (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : ¬ p true 1 4 := fun t => c105 h h1 h3 h0 h2 t _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c9955 h t _x2 _x3 _x14 _x39 _x26 _x29)
  have h9 : ¬ p true 1 2 := fun t => c9956 h t h8 h3 h1 h0 _x39 _x26 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c9960 h t _x2 _x3 _x14 _x39 _x26 _x29)
  have h12 : ¬ p true 2 6 := fun t => c669 h h1 h3 t h8 h2 h11
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 4 5 := fun t => c780 h h5 h10 h13 h6 h7 t
  have h15 : ¬ p true 0 1 := fun t => c41 h h3 t _x29 h11 h2 h0
  have h16 : ¬ p true 1 6 := fun t => c337 h h1 h3 h0 h8 t _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h19 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h19)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c1401 h h15 h9 h4 t _x27 h12 _x39 h19)
  have h23 : ¬ p true 2 4 := fun t => c95 h _x26 h3 t h11 _x29 h22
  have h24 : ¬ p true 0 4 := fun t => c99 h t h3 h0 h22 _x29 h11
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h26 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h24)
  have h27 : ¬ p false 2 3 := fun t => c182 h h26 h18 h17 h6 t h25
  exact c9702 h h25 h26 h13 _x3 h10 h18 _x14 h14 h5 h27 h21 h6 h20
theorem c9962 (_x2 : ¬ p false 0 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 1 4 := fun t => c105 h h0 h8 h1 h5 t _x29
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h9)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c9955 h t _x2 _x3 _x14 _x39 _x26 _x29)
  have h12 : ¬ p true 1 2 := fun t => c9956 h t h11 h8 h0 h1 _x39 _x26 _x29
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c9960 h t _x2 _x3 _x14 _x39 _x26 _x29)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c9961 h t _x2 _x3 _x14 _x39 _x26 _x29)
  have h16 : ¬ p true 2 3 := fun t => c623 h h15 h8 t h14 h5 h11
  have h17 : ¬ p false 0 4 := fun t => c9958 h t h15 h13 h11 h8 h2 h3 h4 h7 _x29
  have h18 : ¬ p true 2 4 := fun t => c683 h h15 h0 h14 t h1 h11
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : ¬ p false 1 5 := fun t => c5470 h h4 t h21 h10 h7 h2 h13 h19
  have h23 : ¬ p true 1 5 := fun t => c99 h h20 h8 h1 t _x29 h14
  exact c10 h h22 h23
theorem c9963 (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 0 4 := fun t => c109 h t h5 _x29 _x28 h7 h6
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 1 5 := fun t => c528 h h9 h0 t h4 h3 h2
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c9962 h t _x3 _x14 _x39 _x26 _x29)
  have h13 : ¬ p true 2 4 := fun t => c107 h _x26 h5 _x29 _x28 t h6
  have h14 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h15 : ¬ p false 1 3 := fun t => c164 h h12 h0 t h3 h2 h14
  have h16 : ¬ p false 0 5 := fun t => c642 h t h12 h14 h2 h3 h4
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h18 : ¬ p true 1 4 := fun t => c115 h _x26 h5 h17 _x28 t h6
  have h19 : ¬ p false 4 5 := fun t => c9612 h h3 h12 h9 h4 h17 h0 h11 t _x26
  have h20 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c1686 h _x3 h15 _x12 t h16 h10 _x14 h19)
  have h22 : ¬ p false 0 6 := fun t => c9740 h _x14 h0 h20 _x28 _x3 h12 t h3 _x26 _x29
  have h23 : ¬ p false 1 6 := fun t => c184 h h12 h0 t h3 h21 h14
  have h24 : p true 0 6 := Classical.byContradiction (fun t => c6 h h22 t)
  have h25 : p true 1 6 := Classical.byContradiction (fun t => c11 h h23 t)
  exact c377 h h24 _x26 h7 h17 _x29 h25
theorem c9964 (_x7 : ¬ p false 1 2) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9962 h t _x3 _x14 _x39 _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : ¬ p true 2 4 := fun t => c107 h _x26 h1 _x29 h9 t h6
  have h11 : ¬ p true 0 4 := fun t => c109 h t h1 _x29 h9 h2 h6
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h14 : ¬ p false 0 5 := fun t => c642 h t h0 h12 h8 h5 h4
  have h15 : ¬ p false 1 3 := fun t => c164 h h0 h3 t h5 h8 h12
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c9963 h t h9 _x3 _x14 _x39 _x26 _x29)
  have h17 : ¬ p false 1 4 := fun t => c176 h h0 h3 t h8 h5 h16
  have h18 : ¬ p false 1 6 := fun t => c182 h h13 h3 t h5 h16 h12
  have h19 : ¬ p false 5 6 := fun t => c628 h h13 h0 h16 h4 t h8
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p false 4 5 := Classical.byContradiction (fun t => c1314 h _x7 h15 h17 h18 h14 _x14 t h19)
  have h22 : ¬ p true 2 6 := fun t => c353 h _x26 h1 _x29 h20 t h2
  have h23 : ¬ p false 2 6 := fun t => c660 h h13 h0 t h5 h4 h21
  exact c15 h h23 h22
theorem c9965 (_x4 : p false 0 4) (_x6 : p false 0 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9964 h t _x3 _x14 _x39 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9962 h t _x3 _x14 _x39 _x26 _x29)
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 1 4 := fun t => c9770 h _x4 _x14 t h4 h0 _x3 h1 _x6 h5 _x26 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 2 4 := fun t => c111 h _x26 h2 _x29 h9 t h3
  have h11 : ¬ p false 2 4 := fun t => c9776 h _x4 _x14 t h9 h4 h0 _x3 h1 _x6 h5 h7
  exact c13 h h11 h10
theorem c9966 (_x6 : p false 0 6) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9964 h t _x3 _x14 _x39 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9962 h t _x3 _x14 _x39 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c314 h _x6 h1 h0 t h4 h5
  have h9 : ¬ p false 1 3 := fun t => c310 h _x6 h1 h0 t h4 _x21
  have h10 : ¬ p false 2 3 := fun t => c262 h _x6 h3 h0 t h4 _x21
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 0 4 := fun t => c9965 h t _x6 _x3 _x14 _x39 _x26 _x29
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c133 h _x26 h13 t _x29 h11 h2
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p false 0 5 := fun t => c522 h t h3 h15 h7 h5 h4
  have h17 : ¬ p false 4 5 := fun t => c430 h _x6 h1 h0 h15 t _x21
  have h18 : ¬ p false 3 4 := fun t => c194 h _x6 h1 h0 h15 t h5
  exact c1686 h _x3 h9 h10 h18 h16 h8 _x14 h17
theorem c9967 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c9966 h t _x21 _x3 _x14 _x39 _x26 _x29
  have h1 : p true 0 6 := Classical.byContradiction (fun t => c6 h h0 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c9964 h t _x3 _x14 _x39 _x26 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9962 h t _x3 _x14 _x39 _x26 _x29)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c144 h _x4 h5 h2 t h7 h9
  have h11 : ¬ p false 1 5 := fun t => c528 h _x4 h5 t h6 h7 h9
  have h12 : ¬ p false 1 3 := fun t => c192 h _x4 h3 h2 t h7 h9
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h15 : ¬ p true 1 6 := fun t => c377 h h1 _x26 h4 h13 _x29 t
  have h16 : ¬ p false 4 5 := fun t => c9612 h h7 h3 _x4 h6 h13 h5 h14 t _x26
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 0 5 := fun t => c318 h t h3 h2 h17 h7 h6
  have h19 : ¬ p false 3 4 := fun t => c546 h _x4 h5 h17 _x21 h6 t
  exact c1686 h _x3 h12 h10 h19 h18 h11 _x14 h16
theorem c9968 (_x16 : p false 3 4) (_x15 : p false 2 6) (_x13 : p false 2 4) (_x4 : ¬ p false 0 4) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x2 : p false 0 2) (_x3 : ¬ p false 0 3) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c762 h t _x7 _x13 _x20 _x18 _x17
  have h1 : ¬ p false 0 5 := fun t => c642 h t _x2 _x13 _x20 _x18 _x17
  have h2 : ¬ p false 1 4 := fun t => c172 h _x2 _x1 t _x16 _x18 _x15
  exact c9849 h _x21 _x16 _x4 h0 h1 _x13 _x7 h2 _x2 _x3 _x17 _x20
theorem c9969 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 4 := fun t => c9967 h t _x21 _x3 _x14 _x39 _x26 _x29
  have h1 : ¬ p false 0 6 := fun t => c9966 h t _x21 _x3 _x14 _x39 _x26 _x29
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c6 h h1 t)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c9964 h t _x3 _x14 _x39 _x26 _x29)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c9962 h t _x3 _x14 _x39 _x26 _x29)
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c642 h t h4 _x13 h12 h9 h8
  have h14 : ¬ p false 1 3 := fun t => c164 h h4 h7 t h9 h12 _x13
  have h15 : ¬ p false 1 5 := fun t => c762 h t h3 _x13 h12 h9 h8
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c351 h h2 h5 _x29 h16 h6 t
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : ¬ p false 3 4 := fun t => c9968 h t h18 _x13 h0 _x21 h3 h4 _x3 h7 h8 h9 h12
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c621 h h2 _x26 h10 h20 _x29 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 2 3 := fun t => c308 h h4 h7 h22 _x21 h8 t
  have h24 : ¬ p false 4 5 := fun t => c758 h h22 h3 _x13 t h8 h9
  exact c1686 h _x3 h14 h23 h19 h13 h15 _x14 h24
theorem c9970 (_x42 : ¬ p true 5 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c9962 h t _x3 _x14 _x39 _x26 _x29)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : ¬ p false 0 6 := fun t => c9966 h t h8 _x3 _x14 _x39 _x26 _x29
  have h10 : ¬ p false 0 4 := fun t => c9967 h t h8 _x3 _x14 _x39 _x26 _x29
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p false 2 4 := fun t => c9969 h t h8 _x3 _x14 _x39 _x26 _x29
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c13 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c111 h _x26 h1 _x29 t h13 h2
  have h15 : ¬ p true 1 5 := fun t => c113 h h11 h1 _x29 t h2 h13
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : ¬ p false 2 3 := fun t => c176 h h0 h3 h16 h7 h5 t
  have h18 : ¬ p false 0 5 := fun t => c522 h t h3 h16 h7 h5 h4
  exact c6842 h h4 h9 h18 _x3 h10 h17 _x14 _x42 h15 _x39 h6 h14
theorem c9971 (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c9964 h t _x3 _x14 _x39 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c9962 h t _x3 _x14 _x39 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 2 3 := fun t => c144 h _x4 h3 h0 t h5 h7
  have h9 : ¬ p false 1 5 := fun t => c528 h _x4 h3 t h4 h5 h7
  have h10 : ¬ p false 1 3 := fun t => c192 h _x4 h1 h0 t h5 h7
  have h11 : ¬ p false 0 6 := fun t => c9965 h _x4 t _x3 _x14 _x39 _x26 _x29
  have h12 : ¬ p false 5 6 := fun t => c9967 h _x4 t _x3 _x14 _x39 _x26 _x29
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h11 t)
  have h16 : ¬ p true 1 6 := fun t => c377 h h15 _x26 h2 h13 _x29 t
  have h17 : ¬ p false 4 5 := fun t => c9612 h h5 h1 _x4 h4 h13 h3 h14 t _x26
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  exact c2185 h h10 h8 _x3 h17 h12 h18 _x14 h0 h9 _x4 h1
theorem c9972 (_x27 : ¬ p true 0 6) (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c9970 h t _x3 _x14 _x39 _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p false 0 4 := fun t => c9971 h t _x3 _x14 _x39 _x26 _x29
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : ¬ p true 1 6 := fun t => c561 h h4 h0 _x29 t h1 h2
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : ¬ p true 1 2 := fun t => c109 h h4 h0 _x29 t h7 h2
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c9964 h t _x3 _x14 _x39 _x26 _x29)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c9962 h t _x3 _x14 _x39 _x26 _x29)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h17 : ¬ p false 1 5 := fun t => c314 h h16 h10 h9 t h12 h13
  have h18 : ¬ p false 5 6 := fun t => c9966 h h16 t _x3 _x14 _x39 _x26 _x29
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h20 : ¬ p true 2 4 := fun t => c113 h h4 h0 _x29 h19 h7 t
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h20)
  have h22 : ¬ p false 1 3 := fun t => c164 h h10 h11 t h13 h15 h21
  have h23 : ¬ p false 3 4 := fun t => c146 h h16 h11 h9 h21 t h13
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c9769 h h21 h18 h15 h6 h22 _x14 t h23 h9 _x3 h10 h16)
  have h26 : ¬ p true 0 2 := fun t => c99 h h4 t h7 h19 _x29 h24
  have h27 : ¬ p false 1 4 := fun t => c176 h h10 h11 t h15 h13 h25
  have h28 : p true 2 3 := Classical.byContradiction (fun t => c1611 h h26 h8 t h20 _x27 h5 _x39 h14)
  have h29 : p true 1 4 := Classical.byContradiction (fun t => c9 h h27 t)
  exact c133 h _x26 h4 h29 _x29 h28 h7
theorem c9973 (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c9962 h t _x3 _x14 _x39 _x26 _x29)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c9970 h t _x3 _x14 _x39 _x26 _x29)
  have h9 : ¬ p false 0 4 := fun t => c9971 h t _x3 _x14 _x39 _x26 _x29
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : ¬ p true 1 2 := fun t => c109 h h10 h6 _x29 t h0 h3
  have h12 : p true 0 6 := Classical.byContradiction (fun t => c9972 h t _x3 _x14 _x39 _x26 _x29)
  have h13 : ¬ p true 1 4 := fun t => c551 h h12 h6 _x29 t h3 h8
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c176 h h7 h1 h14 h5 h2 t
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p false 2 6 := fun t => c6367 h h8 h11 t _x3 h3 _x14 h15 h7 h12 _x29
  have h18 : ¬ p true 2 6 := fun t => c681 h h10 h6 h16 t h8 h3
  exact c15 h h17 h18
theorem c9974 (_x42 : ¬ p true 5 6) (_x4 : p false 0 4) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : ¬ p false 1 4 := fun t => c524 h h1 h3 t h7 h8 h4
  have h10 : ¬ p false 1 6 := fun t => c546 h _x4 h3 t h8 h4 h0
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : ¬ p true 0 3 := fun t => c105 h t _x23 h2 h5 h11 _x29
  have h14 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 h11 h5
  have h15 : ¬ p true 3 5 := fun t => c7804 h _x23 h5 _x26 _x29 h11 t
  have h16 : ¬ p true 2 6 := fun t => c459 h _x26 _x23 t h12 h11 h5
  exact c1743 h h13 h14 _x37 h15 _x27 h16 h6 _x42
theorem c9975 (_x21 : p false 5 6) (_x42 : p true 5 6) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c524 h _x3 h0 t h4 _x21 h1
  have h6 : ¬ p false 1 6 := fun t => c546 h _x4 h0 t _x21 h1 _x16
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h8 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h9 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 h7 h2
  have h10 : ¬ p true 2 4 := fun t => c445 h _x26 _x23 t h7 h8 _x42
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  exact c706 h _x6 _x4 h12 h11 h1 _x21
theorem c9976 (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x10 : ¬ p false 1 5) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 2 6 := fun t => c174 h _x3 _x1 _x9 _x20 t _x12
  have h1 : ¬ p false 2 4 := fun t => c166 h _x6 _x1 _x9 t _x12 _x18
  exact c1524 h _x2 _x7 h1 h0 _x5 _x10 _x19 _x21
theorem c9977 (_x9 : p false 1 4) (_x42 : p true 5 6) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h2 _x29 t h1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p false 5 6 := fun t => c9975 h t _x42 _x4 _x6 h4 h0 _x3 _x39 _x26 _x29
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h10 : ¬ p false 1 5 := fun t => c526 h _x6 h8 t h9 h4 h7
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 0 5 := fun t => c522 h t h8 _x9 h7 h11 h9
  have h13 : ¬ p false 4 5 := fun t => c518 h _x6 h8 _x9 t h9 h11
  have h14 : ¬ p false 2 3 := fun t => c9976 h t h13 h12 _x9 h5 h10 _x6 _x7 _x2 _x3 h8 h11 h7
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c1529 h _x2 _x7 h14 t h12 h10 h13 h5)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c1534 h _x2 _x7 h14 t h12 h10 h13 h5)
  exact c7833 h h8 h4 _x4 _x26 h16 h15 _x42 _x3 h17 _x29
theorem c9978 (_x13 : p false 2 4) (_x12 : p false 2 3) (_x9 : ¬ p false 1 4) (_x21 : ¬ p false 5 6) (_x4 : p false 0 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x23 : p true 0 2) (_x3 : p false 0 3) (_x1 : p false 0 1) (_x18 : p false 3 6) (_x40 : p true 4 5) (_x20 : p false 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : ¬ p false 1 6 := fun t => c186 h _x3 _x1 t _x20 _x13 _x12
  have h2 : ¬ p false 2 6 := fun t => c5367 h _x9 _x18 _x12 _x7 _x21 _x4 _x3 t _x13 _x20 _x6
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  exact c459 h _x26 _x23 h4 h3 h0 _x40
theorem c9979 (_x4 : p false 0 4) (_x27 : ¬ p true 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h2 _x29 t h1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 1 5 := fun t => c526 h h9 h7 t h8 h4 h6
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h12 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c9974 h t _x4 _x27 h3 h0 _x14 _x39 _x26 _x29)
  have h14 : ¬ p false 5 6 := fun t => c9975 h t h13 _x4 h9 h4 h0 h11 _x39 _x26 _x29
  have h15 : ¬ p false 1 4 := fun t => c9977 h t h13 _x4 h9 _x7 _x2 h11 _x39 _x26 _x29
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 2 3 := fun t => c83 h _x26 h0 t _x29 h16 h1
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 2 4 := fun t => c9978 h t h18 h15 h14 _x4 h9 _x7 h0 h11 h7 h12 h1 h6 _x26
  have h20 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c445 h _x26 h0 h20 h16 t h13
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 4 5 := fun t => c544 h h11 h7 h22 h6 t h8
  have h24 : ¬ p false 2 6 := fun t => c178 h _x4 h7 h22 t h18 h4
  have h25 : ¬ p false 0 5 := fun t => c542 h t h7 h22 h6 h4 h8
  exact c1524 h _x2 _x7 h19 h24 h25 h10 h23 h14
theorem c9980 (_x42 : ¬ p true 5 6) (_x33 : ¬ p true 2 3) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x3 : p false 0 3) (_x35 : p true 2 5) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : p false 4 6 := Classical.byContradiction (fun t => c20 h t _x41)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 1 4 := fun t => c9906 h _x27 _x42 _x25 _x24 _x37 _x35 _x38 _x33 t _x41 _x26
  have h3 : ¬ p false 1 4 := fun t => c524 h _x3 _x1 t h0 h1 _x17
  exact c9 h h3 h2
theorem c9981 (_x27 : ¬ p true 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h2 _x29 t h1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 1 5 := fun t => c526 h h12 h7 t h8 h4 h11
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p false 0 4 := fun t => c9979 h t _x27 _x7 _x2 _x14 _x39 _x26 _x29
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c109 h h16 t _x29 h2 h6 h1
  have h18 : ¬ p true 3 5 := fun t => c73 h h16 h0 h2 _x29 t h1
  have h19 : ¬ p true 2 3 := fun t => c85 h h16 h0 t _x29 h14 h1
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h19)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c9980 h t h19 h18 h17 h16 _x27 h3 h5 h6 h7 h8 h10 _x26)
  have h22 : ¬ p true 1 6 := fun t => c441 h h16 h0 h2 t h21 h1
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : p true 2 6 := Classical.byContradiction (fun t => c1746 h h17 h19 h3 h18 _x27 h22 t h10)
  have h25 : ¬ p false 4 5 := fun t => c544 h h5 h7 h23 h11 t h8
  have h26 : ¬ p false 0 5 := fun t => c542 h t h7 h23 h11 h4 h8
  have h27 : ¬ p true 1 4 := fun t => c469 h _x26 h16 t h2 h24 h21
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h27)
  have h29 : ¬ p false 5 6 := fun t => c524 h h5 h7 h28 h11 t h8
  exact c9976 h h20 h25 h26 h28 h29 h13 h12 _x7 _x2 h5 h7 h9 h11
theorem c9982 (_x21 : p false 5 6) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x16 : p false 3 4) (_x23 : p true 0 2) (_x3 : p false 0 3) (_x35 : p true 2 5) (_x1 : p false 0 1) (_x17 : p false 3 5) (_x40 : p true 4 5) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 4 := fun t => c524 h _x3 _x1 t _x20 _x21 _x17
  have h1 : ¬ p false 1 6 := fun t => c546 h _x4 _x1 t _x21 _x17 _x16
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h h1 t)
  exact c455 h _x27 _x23 _x35 _x40 h2 h3
theorem c9983 (_x4 : p false 0 4) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c9981 h t _x7 _x2 _x14 _x39 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 4 := fun t => c71 h _x26 h1 h3 _x29 t h2
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 1 5 := fun t => c528 h _x4 h8 t h9 h10 h12
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p false 5 6 := fun t => c9982 h t _x4 h0 h5 h1 h6 h7 h8 h9 h2 h12
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 0 3 := fun t => c9956 h h3 h16 h1 t h7 _x39 _x26 _x29
  have h18 : ¬ p true 2 3 := fun t => c323 h h0 h1 t _x29 h14 h16
  have h19 : ¬ p true 1 4 := fun t => c431 h h0 h1 h3 t h2 h16
  have h20 : ¬ p true 3 5 := fun t => c311 h h0 h1 h3 _x29 t h16
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h22 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h19)
  have h23 : ¬ p false 0 5 := fun t => c522 h t h8 h22 h12 h10 h9
  have h24 : ¬ p false 2 6 := fun t => c174 h h6 h8 h22 h12 t h21
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h24 t)
  have h26 : ¬ p true 0 4 := fun t => c483 h h0 t h2 h14 h3 h25
  have h27 : p true 2 4 := Classical.byContradiction (fun t => c1645 h h17 h18 h20 _x39 h26 h19 t h11)
  have h28 : ¬ p true 1 6 := fun t => c501 h h0 _x26 h2 h27 h3 t
  have h29 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h28)
  have h30 : ¬ p false 4 5 := fun t => c544 h h6 h8 h29 h12 t h9
  have h31 : ¬ p false 2 4 := fun t => c182 h _x4 h8 h29 h10 h21 t
  exact c1524 h _x2 _x7 h31 h24 h23 h13 h30 h15
theorem c9984 (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h9 : ¬ p false 1 4 := fun t => c524 h h1 h3 t h7 h8 h4
  have h10 : ¬ p false 1 5 := fun t => c536 h h1 h3 t h8 h7 h0
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h13 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 h11 h5
  exact c9909 h _x42 h12 _x25 _x24 _x37 h2 _x38 h13 _x23 h11 h5 h6 _x26
theorem c9985 (_x33 : p true 2 3) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x32 : ¬ p true 1 6) (_x38 : ¬ p true 3 5) (_x24 : ¬ p true 0 3) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x37 : ¬ p true 3 4) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c275 h _x27 t _x29 _x33 _x35 _x42
  have h1 : ¬ p true 1 5 := fun t => c85 h _x25 _x23 _x33 _x29 t _x40
  exact c1243 h h0 _x30 h1 _x32 _x24 _x37 _x38 _x39
theorem c9986 (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h8 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h7 _x29 t h4
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c9981 h t _x7 _x2 _x14 _x39 _x26 _x29)
  have h10 : ¬ p false 0 4 := fun t => c9983 h t _x7 _x2 _x14 _x39 _x26 _x29
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c109 h h11 t _x29 h7 h2 h4
  have h13 : ¬ p true 3 5 := fun t => c73 h h11 h0 h7 _x29 t h4
  have h14 : ¬ p true 1 6 := fun t => c485 h h9 h11 h4 h2 h7 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c9984 h t h13 h12 h11 h8 h0 _x14 _x39 _x26 _x29)
  have h17 : ¬ p true 1 4 := fun t => c431 h h9 h0 h7 t h4 h16
  have h18 : ¬ p true 2 3 := fun t => c9985 h t h17 h16 h14 h13 h12 h11 h9 h8 h0 h2 _x39 h4 _x29
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c186 h h1 h3 h15 h6 t h19
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 0 1 := fun t => c383 h h9 t h7 h21 h4 h16
  have h23 : ¬ p true 1 5 := fun t => c475 h h9 h11 h21 h7 t h16
  exact c1245 h h22 h17 h23 h14 h12 h18 h8 _x39
theorem c9987 (_x4 : p false 0 4) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x3 : p false 0 3) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h4 : ¬ p false 2 4 := fun t => c148 h _x3 h3 _x7 t h2 h0
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p false 2 3 := fun t => c144 h _x4 h3 _x7 t h0 h2
  have h9 : ¬ p false 1 5 := fun t => c528 h _x4 h3 t h6 h0 h2
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h h8 t)
  have h11 : ¬ p true 1 4 := fun t => c83 h _x26 h5 h10 _x29 t h7
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c524 h _x3 h3 h12 h2 t h6
  have h14 : ¬ p false 0 5 := fun t => c522 h t h3 h12 h2 h0 h6
  have h15 : ¬ p false 2 6 := fun t => c248 h _x4 _x3 h0 t _x7 h12
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c1519 h _x2 h8 h4 h15 h14 h9 t h13)
  have h18 : ¬ p true 0 6 := fun t => c9958 h _x4 t _x7 h16 h5 h3 h6 h0 h2 _x29
  have h19 : ¬ p false 0 6 := fun t => c518 h t h3 h12 h17 h6 h0
  exact c6 h h19 h18
theorem c9988 (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c9986 h t _x2 _x14 _x39 _x26 _x29)
  have h2 : ¬ p false 0 4 := fun t => c9987 h t h1 _x2 h0 _x39 _x26 _x29
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h8 : ¬ p false 2 4 := fun t => c148 h h0 h7 h1 t h6 h4
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c13 h h8 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h15 : ¬ p false 1 4 := fun t => c524 h h0 h7 t h6 h14 h12
  have h16 : ¬ p false 2 6 := fun t => c272 h h0 h7 h1 t h14 h12
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h16 t)
  have h19 : ¬ p true 0 3 := fun t => c105 h t h10 h11 h13 h17 _x29
  have h20 : ¬ p true 2 3 := fun t => c83 h _x26 h10 t _x29 h17 h13
  have h21 : ¬ p true 3 5 := fun t => c7804 h h10 h13 _x26 _x29 h17 t
  have h22 : ¬ p true 0 1 := fun t => c9914 h h11 _x42 h3 h10 h17 t _x26 _x29
  have h23 : ¬ p true 1 6 := fun t => c459 h _x26 h10 h18 t h17 h13
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c9911 h _x42 h1 h3 h19 t h11 h21 h20 h10 h17 h13 h5 _x26)
  have h25 : ¬ p true 1 2 := fun t => c71 h _x26 h10 t _x29 h24 h13
  have h26 : ¬ p true 1 5 := fun t => c95 h _x26 h10 h9 h24 _x29 t
  exact c1249 h h22 h25 h26 h23 h19 h20 h21 _x39
theorem c9989 (_x30 : p true 1 4) (_x6 : p false 0 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p true 0 3 := fun t => c105 h t _x23 _x35 h1 _x30 _x29
  have h5 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 _x30 h1
  have h6 : ¬ p true 3 5 := fun t => c7804 h _x23 h1 _x26 _x29 _x30 t
  have h7 : ¬ p true 1 6 := fun t => c445 h _x26 _x23 _x34 _x30 t _x42
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h5)
  have h9 : ¬ p false 3 4 := fun t => c142 h _x6 h0 _x7 h8 t h3
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p true 0 1 := fun t => c39 h _x26 t _x29 h10 _x34 _x35
  have h12 : ¬ p true 1 2 := fun t => c71 h _x26 _x23 t _x29 h10 h1
  have h13 : ¬ p true 1 5 := fun t => c95 h _x26 _x23 _x34 h10 _x29 t
  exact c1249 h h11 h12 h13 h7 h4 h5 h6 _x39
theorem c9990 (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c9988 h t _x2 _x14 _x39 _x26 _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c9986 h t _x2 _x14 _x39 _x26 _x29)
  have h3 : ¬ p false 0 4 := fun t => c9987 h t h2 _x2 h1 _x39 _x26 _x29
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h9 : ¬ p false 2 4 := fun t => c148 h h1 h8 h2 t h7 h5
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h15 : ¬ p true 1 4 := fun t => c9989 h t _x6 h0 h10 h2 h11 h12 _x39 _x26 _x29
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 2 3 := fun t => c234 h _x6 h1 t h2 h16 h7
  have h18 : ¬ p false 1 5 := fun t => c570 h _x6 h1 h13 t h16 h7
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h17 t)
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  exact c85 h h4 h11 h19 _x29 h20 h14
theorem c9991 (_x30 : p true 1 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 0 3 := fun t => c105 h t _x23 _x35 h0 _x30 _x29
  have h2 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 _x30 h0
  have h3 : ¬ p true 3 5 := fun t => c7804 h _x23 h0 _x26 _x29 _x30 t
  have h4 : ¬ p true 1 2 := fun t => c431 h _x27 _x23 t _x30 h0 _x42
  have h5 : ¬ p true 1 5 := fun t => c443 h _x27 _x23 _x34 _x30 t _x42
  have h6 : ¬ p true 0 1 := fun t => c395 h _x27 t _x30 _x34 _x35 _x42
  have h7 : ¬ p true 1 6 := fun t => c445 h _x26 _x23 _x34 _x30 t _x42
  exact c1249 h h6 h4 h5 h7 h1 h2 h3 _x39
theorem c9992 (_x33 : p true 2 3) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c9991 h t _x27 _x42 _x34 _x23 _x35 _x39 _x26 _x29
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : ¬ p true 0 1 := fun t => c35 h _x26 t _x29 _x33 _x34 h1
  have h3 : ¬ p true 1 5 := fun t => c85 h _x25 _x23 _x33 _x29 t h1
  have h4 : ¬ p true 0 3 := fun t => c671 h _x27 t _x33 _x34 h1 _x42
  have h5 : ¬ p true 1 6 := fun t => c791 h t _x29 _x33 _x34 h1 _x42
  have h6 : ¬ p true 3 5 := fun t => c707 h _x27 _x25 _x34 _x33 t _x42
  have h7 : ¬ p true 3 4 := fun t => c715 h _x27 _x25 t _x33 _x35 _x42
  exact c1243 h h2 h0 h3 h5 h4 h7 h6 _x39
theorem c9993 (_x24 : p true 0 3) (_x37 : ¬ p true 3 4) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : ¬ p true 3 5 := fun t => c5792 h h0 _x29 t _x23
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 1 2 := fun t => c107 h _x26 _x24 _x29 t _x34 h2
  have h4 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 _x34 h2 t _x29
  have h5 : ¬ p true 1 6 := fun t => c561 h _x25 _x24 _x29 t _x42 h2
  exact c1237 h h3 _x30 h4 h5 _x33 _x37 h1 _x39
theorem c9994 (_x32 : p true 1 6) (_x24 : ¬ p true 0 3) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 2 := fun t => c501 h _x27 _x26 _x40 _x34 t _x32
  have h1 : ¬ p true 1 5 := fun t => c479 h _x27 _x25 _x34 _x35 t _x32
  have h2 : ¬ p true 0 1 := fun t => c419 h _x26 t _x32 _x36 _x34 _x40
  exact c1259 h h2 h0 _x30 h1 _x24 _x33 _x38 _x39
theorem c9995 (_x28 : p true 1 2) (_x32 : ¬ p true 1 6) (_x24 : ¬ p true 0 3) (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x33 : ¬ p true 2 3) (_x30 : ¬ p true 1 4) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x39 : ¬ p true 3 6) (_x40 : p true 4 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c483 h _x27 _x25 _x40 t _x28 _x36
  have h1 : ¬ p true 0 1 := fun t => c383 h _x27 t _x28 _x34 _x40 _x42
  exact c1245 h h1 _x30 h0 _x32 _x24 _x33 _x37 _x39
theorem c9996 (_x37 : ¬ p true 3 4) (_x36 : p true 2 6) (_x27 : p true 0 6) (_x42 : p true 5 6) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x35 : p true 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 2 3 := fun t => c9992 h t _x27 _x42 _x25 _x34 _x23 _x35 _x39 _x26 _x29
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : ¬ p true 3 5 := fun t => c5792 h h1 _x29 t _x23
  have h3 : ¬ p true 1 4 := fun t => c9991 h t _x27 _x42 _x34 _x23 _x35 _x39 _x26 _x29
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 0 3 := fun t => c9993 h t _x37 h0 h3 _x42 _x25 _x34 _x23 _x39 _x26 _x29
  have h6 : ¬ p true 1 6 := fun t => c9994 h t h5 _x36 h2 h0 h3 _x27 _x25 _x34 _x35 _x39 h4 _x26
  have h7 : ¬ p true 1 2 := fun t => c9995 h t h6 h5 _x37 _x36 h0 h3 _x27 _x42 _x25 _x34 _x39 h4
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1255 h t h7 h3 h6 h5 h0 _x37 _x39)
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c1239 h h7 h3 t h6 h5 h0 h2 _x39)
  exact c415 h _x25 h8 h9 _x42 _x36 _x34
theorem c9997 (_x2 : ¬ p false 0 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c9986 h t _x2 _x14 _x39 _x26 _x29)
  have h9 : ¬ p false 2 4 := fun t => c148 h h0 h2 h8 t h6 h3
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c13 h h9 t)
  have h11 : ¬ p false 0 4 := fun t => c9987 h t h8 _x2 h0 _x39 _x26 _x29
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c9988 h t _x2 _x14 _x39 _x26 _x29)
  have h14 : ¬ p false 0 6 := fun t => c9990 h t _x2 _x14 _x39 _x26 _x29
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h14 t)
  have h16 : ¬ p true 1 4 := fun t => c9991 h t h15 h13 h10 h7 h1 _x39 _x26 _x29
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h18 : ¬ p true 2 3 := fun t => c9992 h t h15 h13 h12 h10 h7 h1 _x39 _x26 _x29
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h20 : ¬ p true 3 5 := fun t => c5792 h h19 _x29 t h7
  have h21 : ¬ p false 2 6 := fun t => c174 h h0 h2 h17 h6 t h19
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c15 h h21 t)
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c9996 h t h22 h15 h13 h12 h10 h7 h1 _x39 _x26 _x29)
  have h24 : ¬ p true 0 1 := fun t => c503 h h15 t _x29 h23 h4 h13
  have h25 : ¬ p true 1 6 := fun t => c597 h _x26 h12 h23 _x29 t h13
  have h26 : ¬ p true 0 3 := fun t => c687 h h15 t h23 h4 h1 h22
  have h27 : ¬ p true 1 5 := fun t => c95 h _x26 h7 h10 h23 _x29 t
  exact c1244 h h24 h16 h27 h25 h26 h18 h20 _x39
theorem c9998 (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9997 h t _x14 _x39 _x26 _x29)
  have h4 : ¬ p false 0 4 := fun t => c4880 h _x14 t h2 h3 h1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 3 4 := fun t => c139 h _x26 h5 t _x29 _x28 h0
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 0 3 := fun t => c109 h h5 t _x29 _x28 h0 h8
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h14 : ¬ p false 2 4 := fun t => c644 h h2 h3 t h12 h13 h10
  have h15 : ¬ p false 1 4 := fun t => c524 h h2 h1 t h12 h13 h10
  have h16 : ¬ p false 1 5 := fun t => c536 h h2 h1 t h13 h12 h7
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h20 : ¬ p true 3 5 := fun t => c135 h _x26 h5 h17 _x28 _x29 t
  have h21 : ¬ p true 2 3 := fun t => c133 h _x26 h5 h18 _x29 t h0
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c9277 h _x42 h9 h20 h21 h6 h5 h18 t h0 h19 h11)
  have h23 : p true 0 6 := Classical.byContradiction (fun t => c9906 h t _x42 h5 h9 h6 h0 h20 h21 h18 h11 _x26)
  exact c501 h h23 _x26 h8 h17 _x28 h22
theorem c9999 (_x30 : p true 1 4) (_x6 : p false 0 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c9998 h t h0 _x14 _x39 _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c9997 h t _x14 _x39 _x26 _x29)
  have h6 : ¬ p false 0 4 := fun t => c4880 h _x14 t h4 h5 h3
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : ¬ p true 3 4 := fun t => c139 h _x26 h7 t _x29 h0 h2
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : ¬ p true 2 3 := fun t => c133 h _x26 h7 _x30 _x29 t h2
  have h15 : ¬ p true 2 6 := fun t => c469 h _x26 h7 _x30 h0 t h1
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h15)
  have h18 : ¬ p false 1 4 := fun t => c176 h h5 h3 t h13 h11 h16
  have h19 : ¬ p false 1 6 := fun t => c188 h h5 h3 t h13 h9 h16
  have h20 : ¬ p false 4 5 := fun t => c626 h _x6 h5 h16 h10 t h13
  have h21 : ¬ p false 1 3 := fun t => c160 h h5 h3 t h9 h13 h17
  have h22 : ¬ p false 0 5 := fun t => c662 h t h5 h17 h13 h9 h10
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c1314 h _x7 h21 h18 h19 h22 _x14 h20 t)
  have h25 : ¬ p true 2 4 := fun t => c477 h _x26 h7 t h0 h23 h1
  have h26 : ¬ p false 2 4 := fun t => c644 h h4 h5 t h13 h24 h10
  exact c13 h h26 h25
theorem c10000 (_x27 : ¬ p true 0 6) (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9997 h t _x14 _x39 _x26 _x29)
  have h4 : ¬ p false 0 4 := fun t => c4880 h _x14 t h2 h3 h1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 3 4 := fun t => c139 h _x26 h5 t _x29 h6 h0
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p false 1 5 := fun t => c526 h h14 h1 t h9 h8 h13
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 1 4 := fun t => c9999 h t h14 _x7 _x14 _x39 _x26 _x29
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h17)
  have h19 : ¬ p false 2 3 := fun t => c176 h h3 h1 h18 h13 h10 t
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h21 : ¬ p true 0 1 := fun t => c37 h h5 t _x29 h20 h0 h11
  have h22 : ¬ p true 0 2 := fun t => c85 h h5 t h20 _x29 h16 h11
  have h23 : ¬ p true 2 4 := fun t => c137 h _x26 h5 t h20 _x29 h16
  exact c9807 h h0 _x27 h21 h17 h23 h22 h6 h5 _x26 _x29
theorem c10001 (_x7 : ¬ p false 1 2) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c9997 h t _x14 _x39 _x26 _x29)
  have h3 : ¬ p false 0 4 := fun t => c4880 h _x14 t h1 h2 h0
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h11 : ¬ p true 0 3 := fun t => c109 h h4 t _x29 h10 h5 h7
  have h12 : ¬ p true 3 4 := fun t => c139 h _x26 h4 t _x29 h10 h5
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c9998 h t h10 _x14 _x39 _x26 _x29)
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c10000 h t _x7 _x14 _x39 _x26 _x29)
  have h16 : ¬ p true 1 4 := fun t => c467 h h15 h4 t h10 h5 h14
  have h17 : ¬ p true 1 6 := fun t => c485 h h15 h4 h7 h5 h10 t
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 2 3 := fun t => c176 h h2 h0 h18 h9 h6 t
  have h21 : ¬ p true 3 5 := fun t => c9808 h h18 h0 h1 h2 t h6 _x26 _x29
  have h22 : ¬ p false 2 6 := fun t => c172 h h2 h0 h18 h13 h6 t
  have h23 : ¬ p false 2 4 := fun t => c184 h h2 h0 h19 h6 h13 t
  have h24 : p true 2 3 := Classical.byContradiction (fun t => c12 h h20 t)
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h26 : p true 2 4 := Classical.byContradiction (fun t => c13 h h23 t)
  have h27 : ¬ p true 0 1 := fun t => c37 h h4 t _x29 h24 h5 h7
  have h28 : ¬ p true 1 5 := fun t => c373 h h15 _x26 t _x29 h24 h25
  exact c8542 h h14 h12 _x39 h11 h7 h25 h27 h21 h26 h24 h28 _x29
theorem c10002 (_x6 : p false 0 6) (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c9997 h t _x14 _x39 _x26 _x29)
  have h4 : ¬ p false 0 4 := fun t => c4880 h _x14 t h2 h3 h1
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c10001 h t _x14 _x39 _x26 _x29)
  have h10 : ¬ p false 1 4 := fun t => c196 h h2 h3 h9 t h8 h6
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c133 h _x26 h5 h11 _x29 t h0
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c148 h h2 h1 h9 t h8 h6
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h16 : ¬ p false 1 5 := fun t => c314 h _x6 h3 h9 t h15 h6
  have h17 : ¬ p false 3 4 := fun t => c142 h _x6 h1 h9 h13 t h8
  have h18 : ¬ p false 5 6 := fun t => c262 h _x6 h1 h9 h13 h15 t
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h17 t)
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c1785 h h4 h10 h14 h17 t h16 _x14 h18)
  have h21 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h22 : ¬ p true 1 6 := fun t => c597 h _x26 h5 h19 _x29 t h21
  have h23 : ¬ p false 1 6 := fun t => c380 h _x6 h20 h15 h13 h9 t
  exact c11 h h23 h22
theorem c10003 (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c9973 h t _x14 _x39 _x26 _x29)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c9997 h t _x14 _x39 _x26 _x29)
  have h9 : ¬ p false 0 4 := fun t => c4880 h _x14 t h7 h8 h0
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c10001 h t _x14 _x39 _x26 _x29)
  have h12 : ¬ p false 1 4 := fun t => c196 h h7 h8 h11 t h5 h2
  have h13 : ¬ p false 2 4 := fun t => c148 h h7 h0 h11 t h5 h2
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h13 t)
  have h16 : ¬ p true 0 3 := fun t => c111 h _x26 t _x29 h14 h15 h6
  have h17 : ¬ p true 2 3 := fun t => c133 h _x26 h10 h14 _x29 t h6
  have h18 : ¬ p false 0 6 := fun t => c10002 h t _x14 _x39 _x26 _x29
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c497 h h19 _x26 h6 h15 h14 t
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h22 : ¬ p false 3 4 := fun t => c200 h h7 h8 h11 h21 h5 t
  have h23 : ¬ p false 5 6 := fun t => c320 h h7 h8 h11 h21 t h1
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c21 h h23 t)
  have h26 : ¬ p true 0 1 := fun t => c503 h h19 t _x29 h24 h3 h25
  have h27 : ¬ p true 1 5 := fun t => c595 h h19 h10 h24 _x29 t h25
  have h28 : ¬ p true 1 2 := fun t => c139 h _x26 h10 h24 _x29 t h6
  have h29 : ¬ p true 3 5 := fun t => c587 h h19 h10 h14 _x29 t h25
  exact c1249 h h26 h28 h27 h20 h16 h17 h29 _x39
theorem c10004 (_x42 : ¬ p true 5 6) (_x27 : ¬ p true 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h2 _x29 t h1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 1 5 := fun t => c526 h h9 h7 t h8 h4 h6
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h14 : ¬ p false 1 4 := fun t => c514 h h9 h7 t h4 h8 h13
  have h15 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c9824 h _x7 h14 _x2 t _x39 _x26 _x29)
  have h17 : ¬ p true 2 3 := fun t => c83 h _x26 h0 t _x29 h15 h1
  have h18 : ¬ p true 3 5 := fun t => c7804 h h0 h1 _x26 _x29 h15 t
  have h19 : ¬ p false 2 4 := fun t => c690 h h9 h16 h8 h12 t h6
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h22 : ¬ p false 1 6 := fun t => c306 h h16 h7 t h13 h12 h20
  have h23 : p true 2 6 := Classical.byContradiction (fun t => c5048 h h17 h18 h5 _x27 _x42 _x26 h0 h21 h1 h11 h2 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  exact c459 h _x26 h0 h23 h24 h15 h1
theorem c10005 (_x3 : ¬ p false 0 3) (_x27 : ¬ p true 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c10004 h t _x27 _x7 _x2 _x39 _x26 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9824 h _x7 t _x2 _x3 _x39 _x26 _x29)
  have h10 : ¬ p true 2 4 := fun t => c107 h _x26 h8 _x29 h2 t h7
  have h11 : ¬ p true 2 5 := fun t => c9956 h h2 h0 h3 h8 t _x39 _x26 _x29
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h10)
  have h13 : ¬ p true 2 3 := fun t => c9817 h t h11 h4 h9 _x2 _x3 _x39 _x26 _x29
  have h14 : ¬ p false 2 3 := fun t => c166 h h1 h5 h9 h12 t h6
  exact c12 h h14 h13
theorem c10006 (_x33 : p true 2 3) (_x27 : ¬ p true 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 3 := Classical.byContradiction (fun t => c10005 h t _x27 _x7 _x2 _x39 _x26 _x29)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c10004 h t _x27 _x7 _x2 _x39 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 4 := fun t => c71 h _x26 h2 h4 _x29 t h3
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p false 1 5 := fun t => c526 h h11 h9 t h10 h6 h8
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c83 h _x26 h2 _x33 _x29 t h3
  have h15 : ¬ p true 0 4 := fun t => c85 h t h2 _x33 _x29 h13 h3
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  exact c9977 h h16 h1 h17 h11 _x7 _x2 h0 _x39 _x26 _x29
theorem c10007 (_x11 : p false 1 6) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x12 : p false 2 3) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x10 : ¬ p false 1 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x14 : p false 2 5) (_x1 : p false 0 1) (_x17 : p false 3 5) : False := by
  have h0 : ¬ p false 5 6 := fun t => c306 h _x3 _x1 _x11 t _x14 _x12
  have h1 : ¬ p false 2 6 := fun t => c300 h _x3 _x1 _x11 t _x14 _x17
  exact c1524 h _x2 _x7 _x13 h1 _x5 _x10 _x19 h0
theorem c10008 (_x27 : ¬ p true 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h2 _x29 t h1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 1 5 := fun t => c526 h h10 h6 t h7 h4 h9
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c10004 h t _x27 _x7 _x2 _x39 _x26 _x29)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c10005 h t _x27 _x7 _x2 _x39 _x26 _x29)
  have h14 : ¬ p false 2 4 := fun t => c690 h h10 h13 h7 h5 t h9
  have h15 : p true 2 4 := Classical.byContradiction (fun t => c13 h h14 t)
  have h16 : ¬ p true 2 3 := fun t => c10006 h t _x27 _x7 _x2 _x39 _x26 _x29
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c730 h h10 t h5 h17 h4 h9
  have h19 : ¬ p false 4 5 := fun t => c674 h h10 h13 h17 h5 t h9
  have h20 : ¬ p false 1 6 := fun t => c10007 h t h19 h18 h17 h14 h13 h11 _x7 _x2 h5 h6 h7
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h22 : ¬ p true 0 4 := fun t => c441 h t h0 h2 h21 h12 h1
  have h23 : ¬ p true 1 4 := fun t => c445 h _x26 h0 h15 t h21 h12
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h25 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h23)
  exact c9977 h h25 h12 h24 h10 _x7 _x2 h13 _x39 _x26 _x29
theorem c10009 (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h2 _x29 t h1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9824 h _x7 t _x2 _x3 _x39 _x26 _x29)
  have h12 : ¬ p true 2 5 := fun t => c9952 h _x7 _x21 _x2 _x3 t _x39 _x26 _x29
  have h13 : ¬ p true 2 4 := fun t => c107 h _x26 h10 _x29 h2 t h1
  have h14 : ¬ p true 2 3 := fun t => c9817 h t h12 h5 h11 _x2 _x3 _x39 _x26 _x29
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h13)
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  exact c9819 h _x21 h16 h4 h15 h5 h11 _x2 _x3 h6 h7 h9
theorem c10010 (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 6 := Classical.byContradiction (fun t => c10008 h t _x7 _x2 _x39 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h4 : ¬ p true 3 4 := fun t => c71 h _x26 h1 h3 _x29 t h2
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c10009 h t _x21 _x7 _x2 _x39 _x26 _x29)
  have h13 : ¬ p false 1 4 := fun t => c524 h h12 h7 t h11 _x21 h8
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : ¬ p true 2 3 := fun t => c83 h _x26 h1 t _x29 h14 h2
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c306 h h12 h7 t _x21 h6 h16
  have h18 : ¬ p false 0 4 := fun t => c676 h t h12 h16 h6 _x21 h11
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p false 2 4 := fun t => c9917 h t h5 _x7 _x21 h18 h6 h16 _x2 h13 h12 h8 h9 h11
  have h21 : ¬ p true 2 4 := fun t => c501 h h0 _x26 h2 t h3 h19
  exact c13 h h20 h21
theorem c10011 (_x3 : ¬ p false 0 3) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c10008 h t _x7 _x2 _x39 _x26 _x29)
  have h9 : ¬ p false 5 6 := fun t => c10010 h t _x7 _x2 _x39 _x26 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 1 4 := fun t => c431 h h8 h6 h5 t h7 h10
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c522 h t h2 h12 h1 h3 h4
  have h14 : ¬ p true 3 4 := fun t => c71 h _x26 h6 h5 _x29 t h7
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h18 : ¬ p true 2 4 := fun t => c107 h _x26 h17 _x29 h5 t h7
  have h19 : ¬ p true 2 5 := fun t => c9956 h h5 h10 h6 h17 t _x39 _x26 _x29
  have h20 : ¬ p true 2 6 := fun t => c349 h _x26 h17 _x29 h5 t h10
  have h21 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h18)
  have h22 : ¬ p true 2 3 := fun t => c9817 h t h19 h16 h12 _x2 _x3 _x39 _x26 _x29
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h20)
  have h24 : ¬ p false 1 6 := fun t => c830 h t h12 h21 h16 h4 h3
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h22)
  have h26 : ¬ p false 1 3 := fun t => c812 h h12 t h4 h16 h23 h1
  have h27 : ¬ p false 1 5 := fun t => c832 h t h12 h21 h23 h3 h4
  have h28 : p false 0 6 := Classical.byContradiction (fun t => c874 h _x2 _x3 h13 t _x7 h26 h27 h24)
  exact c170 h h28 h2 h12 h15 h25 h23
theorem c10012 (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h9 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h8 _x29 t h5
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c10008 h t _x7 _x2 _x39 _x26 _x29)
  have h11 : ¬ p false 5 6 := fun t => c10010 h t _x7 _x2 _x39 _x26 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 1 4 := fun t => c431 h h10 h0 h8 t h5 h12
  have h14 : ¬ p true 3 5 := fun t => c311 h h10 h0 h8 _x29 t h12
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h16 : ¬ p false 0 5 := fun t => c522 h t h2 h15 h7 h4 h3
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c10011 h t _x7 _x2 _x39 _x26 _x29)
  have h18 : ¬ p false 2 4 := fun t => c48 h h17 h2 h15 t h1 h3
  have h19 : p true 2 4 := Classical.byContradiction (fun t => c13 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h8 h19 h5
  have h21 : ¬ p true 1 6 := fun t => c501 h h10 _x26 h5 h19 h8 t
  have h22 : ¬ p true 0 1 := fun t => c383 h h10 t h8 h19 h5 h12
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c1243 h h22 h13 t h21 h20 h9 h14 _x39)
  have h25 : ¬ p false 4 5 := fun t => c544 h h17 h2 h23 h7 t h3
  have h26 : ¬ p false 2 6 := fun t => c300 h h17 h2 h23 t h1 h3
  have h27 : ¬ p true 0 4 := fun t => c475 h h10 t h19 h8 h24 h12
  have h28 : p false 1 5 := Classical.byContradiction (fun t => c1524 h _x2 _x7 h18 h26 h16 t h25 h11)
  have h29 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h27)
  exact c572 h h29 h17 h3 h28 h23 h7
theorem c10013 (_x13 : p false 2 4) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10012 h t _x2 _x39 _x26 _x29)
  have h6 : ¬ p false 1 4 := fun t => c768 h t h5 h3 h0 h4 h2
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h11 : ¬ p false 0 3 := fun t => c268 h t h10 h5 h3 _x21 h4
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c105 h h12 h8 t h9 h7 _x29
  have h14 : ¬ p true 2 3 := fun t => c83 h _x26 h8 t _x29 h7 h9
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c144 h t h10 h5 h15 h4 h2
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p false 1 5 := fun t => c762 h t h5 _x13 h2 h4 h0
  have h19 : ¬ p false 1 3 := fun t => c764 h t h5 _x13 h2 _x21 h0
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c9826 h t h19 h2 h18 _x13 h15 h3 h6 _x2 h11 h0 h4)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h18 t)
  have h22 : ¬ p false 3 4 := fun t => c766 h h20 h5 h3 h0 t h2
  have h23 : ¬ p true 2 4 := fun t => c97 h h12 h8 t h9 h21 _x29
  have h24 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  exact c9855 h h23 h24 h14 h13 h17 h7 h12 _x39 _x26 _x29
theorem c10014 (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c10012 h t _x2 _x39 _x26 _x29)
  have h8 : ¬ p false 1 4 := fun t => c768 h t h7 h5 h2 h6 h4
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c83 h _x26 h0 t _x29 h9 h1
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h13 : ¬ p false 0 6 := fun t => c266 h t h12 h7 h5 h2 h6
  have h14 : ¬ p false 0 3 := fun t => c268 h t h12 h7 h5 _x21 h6
  have h15 : ¬ p false 0 5 := fun t => c264 h t h12 h7 h11 h6 _x21
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : ¬ p false 2 4 := fun t => c10013 h t _x21 _x2 _x39 _x26 _x29
  have h18 : p true 2 4 := Classical.byContradiction (fun t => c13 h h17 t)
  have h19 : ¬ p true 1 5 := fun t => c97 h h16 h0 h18 h1 t _x29
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c750 h h20 h7 h11 h6 h4 t
  exact c8807 h h8 h21 h14 h15 _x2 h13 h17 h7 _x21 h11 h20
theorem c10015 (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c10012 h t _x2 _x39 _x26 _x29)
  have h9 : ¬ p false 0 6 := fun t => c266 h t h1 h8 h0 h2 h3
  have h10 : ¬ p false 1 4 := fun t => c768 h t h8 h0 h2 h3 h6
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h13 : ¬ p true 2 3 := fun t => c83 h _x26 h7 t _x29 h12 h4
  have h14 : ¬ p true 3 5 := fun t => c7804 h h7 h4 _x26 _x29 h12 t
  have h15 : ¬ p false 5 6 := fun t => c10014 h t _x2 _x39 _x26 _x29
  have h16 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h17 : ¬ p true 1 2 := fun t => c431 h h11 h7 t h12 h4 h16
  have h18 : ¬ p true 0 3 := fun t => c551 h h11 t _x29 h12 h4 h16
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c148 h h19 h1 h8 t h6 h3
  have h21 : p true 2 4 := Classical.byContradiction (fun t => c13 h h20 t)
  have h22 : ¬ p true 1 6 := fun t => c445 h _x26 h7 h21 h12 t h16
  have h23 : ¬ p true 1 5 := fun t => c443 h h11 h7 h21 h12 t h16
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h25 : p true 0 1 := Classical.byContradiction (fun t => c1249 h t h17 h23 h22 h18 h13 h14 _x39)
  have h26 : ¬ p false 3 4 := fun t => c766 h h24 h8 h0 h2 t h6
  have h27 : ¬ p true 3 4 := fun t => c503 h h11 h25 _x29 t h4 h16
  exact c16 h h26 h27
theorem c10016 (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10015 h t _x39 _x26 _x29)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c404 h h1 h0 t h4 _x21 h2
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p false 1 3 := fun t => c284 h h1 h0 t h7 _x21 h2
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h11 : ¬ p false 0 4 := fun t => c648 h t h1 h2 h10 h7 h4
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h13 : ¬ p false 1 6 := fun t => c304 h h1 h0 t h7 h10 h2
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h16 : ¬ p true 2 4 := fun t => c107 h _x26 h15 _x29 h9 t h14
  have h17 : ¬ p true 3 4 := fun t => c9845 h t h12 h9 h6 h15 _x39 _x26 _x29
  have h18 : ¬ p true 2 3 := fun t => c115 h _x26 h15 t h9 h6 h14
  have h19 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h16)
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h17)
  have h21 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h22 : ¬ p false 0 5 := fun t => c642 h t h1 h19 h4 h7 h10
  have h23 : ¬ p false 0 6 := fun t => c634 h t h1 h19 h20 h10 _x21
  exact c5102 h h8 h13 h11 h4 h7 h23 _x3 h22 h2 _x7 h21
theorem c10017 (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10015 h t _x39 _x26 _x29)
  have h7 : ¬ p false 0 4 := fun t => c648 h t h6 h1 h2 h3 h5
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h10 : ¬ p false 1 6 := fun t => c304 h h6 h9 t h3 h2 h1
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h14 : ¬ p false 1 4 := fun t => c404 h h6 h9 t h5 h13 h1
  have h15 : ¬ p false 1 3 := fun t => c284 h h6 h9 t h3 h13 h1
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c10016 h t h13 _x7 _x39 _x26 _x29)
  have h18 : ¬ p false 4 5 := fun t => c652 h h17 h6 h1 t h5 h3
  have h19 : ¬ p false 2 4 := fun t => c644 h h17 h6 t h5 h13 h2
  have h20 : ¬ p false 3 4 := fun t => c656 h h17 h6 h1 h13 h5 t
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c7498 h h10 _x7 h15 h7 h17 t h1 h6 h18 h13 h19)
  have h22 : p true 2 4 := Classical.byContradiction (fun t => c13 h h19 t)
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h20 t)
  have h24 : ¬ p false 2 3 := fun t => c296 h h6 h9 h21 h13 h3 t
  have h25 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h0 h22 h12
  have h26 : ¬ p true 0 6 := fun t => c501 h t _x26 h12 h22 h0 h11
  have h27 : ¬ p true 3 5 := fun t => c135 h _x26 h8 h22 h0 _x29 t
  have h28 : ¬ p true 2 5 := fun t => c139 h _x26 h8 h23 _x29 h0 t
  have h29 : ¬ p true 0 2 := fun t => c71 h _x26 t h0 _x29 h23 h12
  have h30 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h31 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h26)
  have h32 : ¬ p true 1 5 := fun t => c8025 h h30 h17 h10 h31 h20 h3 h8 t _x26 h16 _x29 h2
  have h33 : ¬ p true 0 1 := fun t => c35 h _x26 t _x29 h30 h22 h12
  exact c1105 h h33 h29 h25 h26 h32 h28 h27 _x42
theorem c10018 (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c10015 h t _x39 _x26 _x29)
  have h6 : ¬ p false 0 4 := fun t => c648 h t h5 h0 h1 h2 h4
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h9 : ¬ p false 1 6 := fun t => c304 h h5 h8 t h2 h1 h0
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h12 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c10017 h t _x7 _x39 _x26 _x29)
  have h14 : ¬ p true 3 4 := fun t => c597 h _x26 h7 t _x29 h10 h13
  have h15 : ¬ p true 0 3 := fun t => c561 h h7 t _x29 h10 h13 h11
  have h16 : ¬ p true 2 4 := fun t => c477 h _x26 h7 t h12 h10 h13
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h14)
  have h18 : ¬ p false 1 4 := fun t => c52 h h5 h8 t h17 h1 h0
  have h19 : ¬ p false 0 6 := fun t => c646 h t h5 h0 h1 h17 h4
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : p true 0 6 := Classical.byContradiction (fun t => c6 h h19 t)
  have h22 : ¬ p true 2 6 := fun t => c469 h _x26 h7 h20 h12 t h13
  have h23 : ¬ p true 3 5 := fun t => c587 h h21 h7 h20 _x29 t h13
  have h24 : ¬ p true 2 5 := fun t => c485 h h21 h7 h11 t h12 h10
  exact c9947 h h16 h24 h22 h23 h15 h14 h21 h13 h20 _x39 h11
theorem c10019 (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c10015 h t _x39 _x26 _x29)
  have h6 : ¬ p false 1 6 := fun t => c304 h h5 h3 t h2 h4 h1
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c10018 h t _x39 _x26 _x29)
  have h9 : ¬ p false 0 6 := fun t => c266 h t h3 h8 h1 h4 h2
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c621 h h10 _x26 h0 t _x29 h7
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p false 1 4 := fun t => c768 h t h8 h1 h4 h2 h14
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p false 0 4 := fun t => c648 h t h5 h1 h4 h2 h14
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p false 0 3 := fun t => c268 h t h3 h8 h1 _x21 h2
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p false 2 3 := fun t => c9858 h h12 t h17 h1 h8 h15 h5 h19 h4 _x26 _x29
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c12 h h21 t)
  have h23 : ¬ p true 2 4 := fun t => c239 h h10 h20 h22 t h16 h7
  have h24 : ¬ p true 2 6 := fun t => c253 h h10 h18 h16 _x29 h22 t
  have h25 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h23)
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h24)
  exact c9968 h h12 h26 h25 h17 _x21 h8 h5 h19 h3 h4 h2 h14
theorem c10020 (_x39 : ¬ p true 3 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c9809 h t _x39 _x26 _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c9951 h t _x39 _x26 _x29)
  have h6 : p false 2 5 := Classical.byContradiction (fun t => c10003 h t _x39 _x26 _x29)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c10015 h t _x39 _x26 _x29)
  have h8 : ¬ p false 1 6 := fun t => c304 h h7 h5 t h3 h4 h6
  have h9 : ¬ p false 0 4 := fun t => c648 h t h7 h6 h4 h3 h2
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h11 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c10018 h t _x39 _x26 _x29)
  have h13 : ¬ p false 0 6 := fun t => c266 h t h5 h12 h6 h4 h3
  have h14 : ¬ p false 1 4 := fun t => c768 h t h12 h6 h4 h3 h2
  have h15 : p true 0 6 := Classical.byContradiction (fun t => c6 h h13 t)
  have h16 : ¬ p true 3 4 := fun t => c621 h h15 _x26 h0 t _x29 h10
  have h17 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c10019 h t _x39 _x26 _x29
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c561 h h11 t _x29 h10 h19 h0
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 2 4 := fun t => c148 h h21 h5 h12 t h2 h3
  have h23 : ¬ p false 4 5 := fun t => c652 h h21 h7 h6 t h2 h3
  have h24 : ¬ p false 2 6 := fun t => c152 h h21 h5 h12 t h2 h17
  exact c1830 h h9 h14 h22 h23 h13 h8 h24 h18
theorem c10021 (_x3 : ¬ p false 0 3) (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 0 6 := fun t => c375 h t _x26 h2 h0 _x29 h1
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 3 4 := fun t => c71 h _x26 h5 h0 _x29 t h6
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c313 h _x26 h5 h0 _x29 h1 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h14 : ¬ p true 1 6 := fun t => c367 h _x26 h13 h1 t h0 h2
  have h15 : ¬ p true 1 4 := fun t => c105 h h13 h5 h2 h6 t _x29
  have h16 : ¬ p true 0 4 := fun t => c109 h t h13 _x29 h0 h2 h6
  have h17 : ¬ p true 2 4 := fun t => c107 h _x26 h13 _x29 h0 t h6
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c1860 h h16 h15 h17 h7 h3 h14 t h9)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h17)
  have h21 : ¬ p true 1 5 := fun t => c343 h _x26 h5 h19 h1 _x29 t
  have h22 : ¬ p true 0 1 := fun t => c283 h _x26 t _x29 h1 h19 h2
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h21)
  have h24 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h22)
  have h25 : ¬ p false 3 5 := fun t => c526 h h4 h24 h23 t h8 h12
  have h26 : ¬ p false 2 6 := fun t => c414 h h18 h24 h23 h10 t h20
  have h27 : ¬ p false 3 6 := fun t => c534 h h18 h24 h23 h10 t h8
  have h28 : ¬ p false 1 3 := fun t => c594 h h4 h18 h8 t h23 h10
  exact c1424 h _x2 _x7 _x14 h26 _x3 h28 h25 h27
theorem c10022 (_x30 : p true 1 4) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 h0
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h2
  have h4 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 h0 t
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : ¬ p true 2 3 := fun t => c83 h _x26 _x23 t _x29 _x30 h2
  have h7 : ¬ p true 3 5 := fun t => c7804 h _x23 h2 _x26 _x29 _x30 t
  have h8 : ¬ p true 0 3 := fun t => c105 h t _x23 _x35 h2 _x30 _x29
  exact c1743 h h8 h6 h3 h7 h1 _x36 h5 h4
theorem c10023 (_x24 : p true 0 3) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x36 : ¬ p true 2 6) (_x35 : p true 2 5) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 h0
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 1 6 := fun t => c367 h _x26 _x24 h0 t _x28 _x35
  have h4 : ¬ p true 0 4 := fun t => c109 h t _x24 _x29 _x28 _x35 h2
  exact c1860 h h4 _x30 _x34 _x37 h1 h3 _x36 _x42
theorem c10025 (_x33 : ¬ p true 2 3) (_x24 : ¬ p true 0 3) (_x36 : ¬ p true 2 6) (_x27 : ¬ p true 0 6) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x41 : ¬ p true 4 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1743 h _x24 _x33 _x37 t _x27 _x36 _x41 _x42)
  exact c5792 h h0 _x29 h1 _x23
theorem c10026 (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h0 t _x35
  have h2 : ¬ p true 1 4 := fun t => c10022 h t h1 _x35 _x28 _x23 _x26 _x29
  have h3 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 h0
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h4
  have h6 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 h0 t
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : ¬ p true 0 3 := fun t => c10023 h t _x34 h2 h1 _x35 h5 h6 _x28 _x26 _x29
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c10025 h t h8 h1 h3 h5 h6 _x23 h7 _x29)
  have h10 : ¬ p true 0 4 := fun t => c37 h t _x22 _x29 h9 _x35 h4
  have h11 : ¬ p true 1 6 := fun t => c303 h _x26 _x22 t h0 h9 _x35
  exact c1860 h h10 h2 _x34 h5 h3 h11 h1 h6
theorem c10027 (_x22 : p true 0 1) (_x35 : p true 2 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : ¬ p true 0 6 := fun t => c375 h t _x26 _x35 _x28 _x29 h0
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h2
  have h4 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 h0 t
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10026 h t _x22 _x35 _x28 _x23 _x26 _x29)
  have h7 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 _x28 h6 h2
  have h8 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h6 h2
  have h9 : ¬ p true 3 5 := fun t => c45 h _x23 _x22 _x29 t h2 h6
  exact c9902 h h1 h4 h6 h7 h3 h9 h8 _x22 h2 h5 _x26
theorem c10028 (_x14 : ¬ p false 2 5) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h2 _x29 t h1
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : ¬ p true 5 6 := fun t => c313 h _x26 h0 h2 _x29 h5 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c10021 h t _x14 _x7 _x2 _x26 _x29)
  have h12 : ¬ p true 0 1 := fun t => c10027 h t h10 h2 h0 _x26 _x29
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 1 5 := fun t => c536 h h11 h13 t h7 h9 h4
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : ¬ p true 2 6 := fun t => c343 h _x26 h0 t h5 _x29 h15
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : ¬ p true 1 4 := fun t => c10022 h t h16 h10 h2 h0 _x26 _x29
  have h19 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h20 : ¬ p false 3 5 := fun t => c524 h h11 h13 h19 h9 h7 t
  have h21 : ¬ p false 2 3 := fun t => c174 h h11 h13 h19 h9 h17 t
  have h22 : p true 3 5 := Classical.byContradiction (fun t => c17 h h20 t)
  have h23 : ¬ p true 1 6 := fun t => c319 h _x26 h0 h2 t h5 h22
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h25 : ¬ p false 4 5 := fun t => c548 h h11 h13 h24 h7 t h4
  have h26 : ¬ p false 2 4 := fun t => c180 h h11 h13 h24 h17 t h4
  have h27 : ¬ p false 0 5 := fun t => c564 h t h11 h4 h19 h24 h7
  exact c1536 h _x2 _x7 h21 h26 h27 h14 h20 h25
theorem c10029 (_x30 : p true 1 4) (_x27 : ¬ p true 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10028 h t _x7 _x2 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : ¬ p true 3 4 := fun t => c71 h _x26 h2 h4 _x29 t h3
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : ¬ p true 5 6 := fun t => c313 h _x26 h2 h4 _x29 h7 t
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 2 3 := fun t => c83 h _x26 h2 t _x29 _x30 h3
  have h13 : ¬ p true 3 5 := fun t => c7804 h h2 h3 _x26 _x29 _x30 t
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h16 : ¬ p false 0 4 := fun t => c714 h h0 t h6 h14 h1 h9
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c223 h h17 h2 t h7 _x29 _x30
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c10025 h h12 t h18 _x27 h5 h8 h2 h10 _x29)
  have h21 : ¬ p true 2 4 := fun t => c107 h _x26 h20 _x29 h4 t h3
  have h22 : ¬ p true 1 6 := fun t => c579 h _x26 h20 h7 t _x30 h3
  have h23 : p false 2 4 := Classical.byContradiction (fun t => c13 h t h21)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h25 : ¬ p false 0 3 := fun t => c690 h h0 t h15 h1 h23 h11
  have h26 : ¬ p false 1 3 := fun t => c802 h h24 t h6 h23 h1 h9
  have h27 : ¬ p false 1 4 := fun t => c834 h h24 t h6 h14 h1 h9
  exact c8101 h h23 h25 _x2 h16 h0 h26 _x7 h24 h6 h15 h27 h19
theorem c10030 (_x32 : p true 1 6) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x39 : p true 3 6) (_x41 : ¬ p true 4 6) (_x26 : p true 0 5) : False := by
  have h0 : ¬ p true 1 5 := fun t => c329 h _x26 _x23 _x33 _x39 _x32 t
  have h1 : ¬ p true 3 5 := fun t => c319 h _x26 _x23 _x28 _x32 _x39 t
  exact c1787 h _x30 _x34 _x37 _x41 h0 _x35 h1 _x42
theorem c10031 (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x14 : p false 2 5) (_x37 : ¬ p true 3 4) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c1860 h _x25 _x30 _x34 _x37 _x27 _x32 t _x42)
  have h6 : ¬ p false 1 5 := fun t => c478 h h2 h4 h1 _x14 t h0
  have h7 : ¬ p true 1 5 := fun t => c343 h _x26 _x23 h5 h3 _x29 t
  exact c10 h h6 h7
theorem c10032 (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h0
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 h2 t
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : ¬ p true 1 6 := fun t => c10030 h t _x33 _x34 _x30 _x35 h1 h3 _x28 _x23 h2 h4 _x26
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c10031 h t h5 _x34 _x30 _x27 _x14 h1 h3 _x23 _x26 _x29)
  have h7 : ¬ p true 3 5 := fun t => c73 h h6 _x23 _x28 _x29 t h0
  have h8 : ¬ p true 1 5 := fun t => c85 h h6 _x23 _x33 _x29 t h0
  exact c1787 h _x30 _x34 h1 h4 h8 _x35 h7 h3
theorem c10033 (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h2
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h3)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 h5 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p false 0 3 := fun t => c682 h h1 t h4 h9 _x14 h7
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c10032 h t _x34 _x30 _x27 _x35 _x14 _x28 _x23 _x26 _x29
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h14 : ¬ p true 3 5 := fun t => c5792 h h13 _x29 t _x23
  have h15 : ¬ p false 0 4 := fun t => c714 h h1 t h4 h13 _x14 h7
  have h16 : ¬ p false 1 6 := fun t => c834 h t h0 h4 h13 _x14 h7
  have h17 : p true 1 5 := Classical.byContradiction (fun t => c1787 h _x30 _x34 h3 h8 t _x35 h14 h6)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h15 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  exact c581 h h18 h11 h5 h19 h17 h2
theorem c10034 (_x27 : ¬ p true 0 6) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : ¬ p true 2 5 := fun t => c10027 h _x22 t h1 h0 _x26 _x29
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c10028 h t _x7 _x2 _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h1 _x29 t h4
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h7 : ¬ p true 5 6 := fun t => c313 h _x26 h0 h1 _x29 h6 t
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : ¬ p true 1 4 := fun t => c10029 h t _x27 _x7 _x2 _x26 _x29
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10033 h t h9 _x27 h2 h3 h1 h0 _x26 _x29)
  have h11 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h1 h10 h4
  have h12 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h10 h4
  have h13 : ¬ p true 3 5 := fun t => c45 h h0 _x22 _x29 t h4 h10
  exact c9902 h _x27 h7 h10 h11 h5 h13 h12 _x22 h4 h8 _x26
theorem c10035 (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x27 : p true 0 6) (_x35 : ¬ p true 2 5) (_x14 : p false 2 5) (_x28 : p true 1 2) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c619 h _x27 _x26 h1 t _x29 h2
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h1
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h7 : ¬ p true 5 6 := fun t => c313 h _x26 _x23 _x28 _x29 h2 t
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : ¬ p true 1 5 := fun t => c371 h _x27 _x26 t _x28 _x33 h2
  have h10 : ¬ p true 1 6 := fun t => c10030 h t _x33 _x34 h3 _x35 h5 h7 _x28 _x23 h2 h8 _x26
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c1787 h h3 _x34 h5 h8 h9 _x35 t h7)
  have h13 : ¬ p true 2 6 := fun t => c8886 h _x28 h3 _x35 h7 t _x34 _x27 h9 _x26 _x29
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h15 : ¬ p true 0 4 := fun t => c73 h t _x23 _x28 _x29 h12 h1
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h18 : ¬ p false 3 5 := fun t => c838 h h14 h4 h6 t _x14 h16
  have h19 : ¬ p false 0 6 := fun t => c478 h t h17 h0 _x14 h11 h14
  exact c6727 h h18 h19 _x29
theorem c10036 (_x34 : ¬ p true 2 4) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10034 h t _x22 _x7 _x2 _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c619 h h2 _x26 h0 t _x29 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h7 : ¬ p true 2 5 := fun t => c10027 h _x22 t h6 h5 _x26 _x29
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10028 h t _x7 _x2 _x26 _x29)
  have h9 : ¬ p true 3 4 := fun t => c71 h _x26 h5 h6 _x29 t h0
  have h10 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c313 h _x26 h5 h6 _x29 h1 t
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h15 : ¬ p true 2 3 := fun t => c10035 h t _x34 h2 h7 h8 h6 h5 _x26 _x29
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h17 : ¬ p true 3 5 := fun t => c5792 h h16 _x29 t h5
  have h18 : ¬ p false 1 6 := fun t => c834 h t h4 h10 h16 h8 h12
  have h19 : ¬ p false 1 3 := fun t => c796 h h4 t h16 h8 h12 h14
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c1787 h h3 _x34 h9 h13 t h7 h17 h11)
  have h22 : ¬ p true 2 6 := fun t => c343 h _x26 h5 t h1 _x29 h21
  have h23 : ¬ p true 0 4 := fun t => c603 h h2 t h0 h21 _x29 h1
  have h24 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h22)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h23)
  have h26 : ¬ p false 1 5 := fun t => c836 h t h4 h10 h16 h24 h12
  have h27 : ¬ p false 0 3 := fun t => c692 h h25 t h20 h8 h24 h14
  have h28 : ¬ p false 0 6 := fun t => c714 h t h25 h10 h16 h8 h12
  have h29 : ¬ p false 0 5 := fun t => c726 h t h25 h14 h24 h16 h20
  exact c874 h _x2 h27 h29 h28 _x7 h19 h26 h18
theorem c10037 (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : ¬ p true 3 4 := fun t => c71 h _x26 h0 h2 _x29 t h1
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : ¬ p true 5 6 := fun t => c313 h _x26 h0 h2 _x29 h4 t
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : ¬ p true 2 5 := fun t => c10027 h _x22 t h2 h0 _x26 _x29
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c10034 h t _x22 _x7 _x2 _x26 _x29)
  have h9 : ¬ p true 1 4 := fun t => c619 h h8 _x26 h1 t _x29 h4
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10036 h t _x22 _x7 _x2 _x26 _x29)
  have h11 : ¬ p true 0 4 := fun t => c255 h h8 t h10 h2 _x29 h4
  have h12 : ¬ p true 3 5 := fun t => c639 h h8 h0 h10 h1 t h4
  have h13 : ¬ p true 2 3 := fun t => c739 h h8 _x26 h1 h10 t h4
  have h14 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h2 h10 h1
  have h15 : ¬ p true 1 6 := fun t => c501 h h8 _x26 h1 h10 h2 t
  have h16 : ¬ p true 2 6 := fun t => c6830 h h7 h11 t h12 _x22 h9 h0 h5 h8 _x29
  exact c1742 h h14 h13 h3 h12 h15 h16 h6 h5
theorem c10038 (_x27 : ¬ p true 0 6) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c10037 h t _x7 _x2 _x26 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p false 2 5 := Classical.byContradiction (fun t => c10028 h t _x7 _x2 _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 3 4 := fun t => c71 h _x26 h3 h5 _x29 t h4
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h6)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h9 : ¬ p true 5 6 := fun t => c313 h _x26 h3 h5 _x29 h8 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 1 4 := fun t => c10029 h t _x27 _x7 _x2 _x26 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 3 5 := fun t => c514 h h11 h1 h13 h7 t h10
  have h15 : ¬ p false 2 4 := fun t => c394 h h11 h1 h13 t h2 h10
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h17 : p true 2 4 := Classical.byContradiction (fun t => c13 h h15 t)
  have h18 : ¬ p false 2 3 := fun t => c5792 h t _x29 h16 h3
  have h19 : ¬ p true 1 6 := fun t => c319 h _x26 h3 h5 t h8 h16
  have h20 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h5 h17 h4
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h23 : ¬ p false 1 5 := fun t => c562 h h11 h22 h7 h13 t h10
  have h24 : ¬ p false 4 5 := fun t => c548 h h22 h1 h21 h10 t h7
  have h25 : ¬ p false 0 5 := fun t => c564 h t h22 h7 h13 h21 h10
  exact c1536 h _x2 _x7 h18 h15 h25 h23 h14 h24
theorem c10039 (_x34 : ¬ p true 2 4) (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10038 h t _x7 _x2 _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c619 h h2 _x26 h0 t _x29 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 2 5 := fun t => c375 h h2 _x26 t h5 _x29 h1
  have h7 : ¬ p true 0 1 := fun t => c10037 h t _x7 _x2 _x26 _x29
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c10028 h t _x7 _x2 _x26 _x29)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : ¬ p true 3 4 := fun t => c71 h _x26 h10 h5 _x29 t h0
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h13 : ¬ p true 5 6 := fun t => c313 h _x26 h10 h5 _x29 h1 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h18 : ¬ p true 2 3 := fun t => c10035 h t _x34 h2 h6 h9 h5 h10 _x26 _x29
  have h19 : ¬ p false 0 6 := fun t => c394 h t h8 h4 h17 h9 h14
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h19 _x29)
  have h22 : ¬ p true 3 5 := fun t => c5792 h h20 _x29 t h10
  have h23 : ¬ p false 0 5 := fun t => c50 h t h8 h4 h12 h20 h9
  have h24 : ¬ p false 1 6 := fun t => c834 h t h4 h12 h20 h9 h14
  have h25 : ¬ p false 1 3 := fun t => c796 h h4 t h20 h9 h14 h16
  have h26 : ¬ p false 0 3 := fun t => c524 h t h8 h4 h16 h14 h21
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c1787 h h3 _x34 h11 h15 t h6 h22 h13)
  have h28 : p false 1 5 := Classical.byContradiction (fun t => c874 h _x2 h26 h23 h19 _x7 h25 t h24)
  have h29 : ¬ p true 2 6 := fun t => c343 h _x26 h10 t h1 _x29 h27
  have h30 : ¬ p false 2 6 := fun t => c836 h h28 h4 h12 h20 t h14
  exact c15 h h30 h29
theorem c10040 (_x7 : ¬ p false 1 2) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : ¬ p true 5 6 := fun t => c313 h _x26 h0 h5 _x29 h1 t
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10028 h t _x7 _x2 _x26 _x29)
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c10038 h t _x7 _x2 _x26 _x29)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10039 h t _x7 _x2 _x26 _x29)
  have h11 : ¬ p true 0 4 := fun t => c255 h h9 t h10 h5 _x29 h1
  have h12 : ¬ p true 2 3 := fun t => c739 h h9 _x26 h2 h10 t h1
  have h13 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 h5 h10 h2
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  exact c676 h h14 h16 h15 h8 h7 h4
theorem c10041 (_x28 : p true 1 2) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 3 4 := fun t => c71 h _x26 h4 _x28 _x29 t h6
  have h10 : ¬ p true 0 1 := fun t => c10027 h t _x35 _x28 h4 _x26 _x29
  have h11 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h10)
  have h13 : ¬ p false 2 3 := fun t => c142 h h1 h12 h3 t h11 h8
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c83 h _x26 h4 h14 _x29 t h6
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c514 h h1 h12 h16 h11 t h2
  have h18 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h19 : ¬ p true 0 4 := fun t => c73 h t h4 _x28 _x29 h18 h6
  have h20 : ¬ p true 1 6 := fun t => c319 h _x26 h4 _x28 t h5 h18
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : p true 2 6 := Classical.byContradiction (fun t => c1860 h h19 h15 _x34 h9 _x27 h20 t _x42)
  have h23 : ¬ p false 1 5 := fun t => c474 h h1 h21 h0 h3 t h2
  have h24 : ¬ p true 1 5 := fun t => c343 h _x26 h4 h22 h5 _x29 t
  exact c10 h h23 h24
theorem c10042 (_x30 : p true 1 4) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : ¬ p true 2 3 := fun t => c83 h _x26 h3 t _x29 _x30 h5
  have h8 : ¬ p true 3 5 := fun t => c7804 h h3 h5 _x26 _x29 _x30 t
  have h9 : ¬ p true 2 6 := fun t => c821 h _x30 _x29 h4 t _x35 h5
  have h10 : ¬ p true 0 3 := fun t => c105 h t h3 _x35 h5 _x30 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h8)
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c10025 h h7 h10 h9 _x27 t _x42 h3 h6 _x29)
  have h14 : ¬ p false 0 1 := fun t => c262 h h0 t h2 h11 h12 h1
  have h15 : ¬ p true 0 1 := fun t => c41 h h3 t _x29 h13 h5 _x35
  exact c1 h h14 h15
theorem c10043 (_x22 : p true 0 1) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c10042 h t _x35 _x27 _x42 _x2 _x26 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h0)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 3 4 := fun t => c41 h h4 _x22 _x29 t h6 _x35
  have h8 : ¬ p true 2 6 := fun t => c283 h _x26 _x22 _x29 h5 t _x35
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : ¬ p false 3 5 := fun t => c786 h h1 h3 h10 h2 t h9
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : ¬ p false 2 3 := fun t => c5792 h t _x29 h12 h4
  have h14 : ¬ p true 1 6 := fun t => c305 h h4 _x22 t h5 h12 _x35
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c1860 h t h0 _x34 h7 _x27 h14 h8 _x42)
  exact c37 h h16 _x22 _x29 h15 _x35 h6
theorem c10044 (_x32 : p true 1 6) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : ¬ p true 1 5 := fun t => c329 h _x26 _x23 _x33 h0 _x32 t
  have h3 : ¬ p true 2 6 := fun t => c339 h _x26 _x23 t _x32 _x29 _x38
  exact c1399 h _x22 _x28 _x30 h2 _x27 h3 h1 _x42
theorem c10045 (_x25 : ¬ p true 0 4) (_x32 : ¬ p true 1 6) (_x37 : ¬ p true 3 4) (_x22 : ¬ p true 0 1) (_x28 : ¬ p true 1 2) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c1860 h _x25 _x30 _x34 _x37 _x27 _x32 t _x42)
  have h3 : p true 1 5 := Classical.byContradiction (fun t => c1300 h _x22 _x28 t _x32 _x25 _x34 _x37 h1)
  exact c343 h _x26 _x23 h2 h0 _x29 h3
theorem c10046 (_x37 : ¬ p true 3 4) (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x35 : p true 2 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c10043 h t _x34 _x35 _x27 _x42 _x2 _x26 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p true 1 2 := fun t => c10041 h t _x34 _x35 _x27 _x42 _x2 _x26 _x29
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : ¬ p true 1 4 := fun t => c10042 h t _x35 _x27 _x42 _x2 _x26 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : ¬ p false 3 5 := fun t => c514 h h6 h1 h5 h13 t h7
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c10044 h t h15 _x33 h0 h2 h4 _x27 _x42 h9 _x26 _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c244 h h6 t h13 h3 h8 h17
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c10045 h t h16 _x37 h0 h2 _x34 h4 _x27 _x42 h9 _x26 _x29)
  have h21 : ¬ p true 2 6 := fun t => c701 h h20 h19 h10 t _x35 h11
  have h22 : ¬ p true 1 5 := fun t => c85 h h20 h9 _x33 _x29 t h11
  exact c1399 h h0 h2 h4 h22 _x27 h21 h12 _x42
theorem c10047 (_x16 : p false 3 4) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x7 : p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c146 h _x6 _x1 _x7 _x13 _x16 t
  have h1 : ¬ p false 0 3 := fun t => c242 h _x6 t _x16 _x9 _x7 _x15
  have h2 : ¬ p false 1 3 := fun t => c158 h _x6 _x1 t _x16 _x13 _x15
  exact c1681 h h1 h2 _x12 h0 _x5 _x10 _x14 _x19
theorem c10049 (_x3 : p false 0 3) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c10047 h t _x12 _x10 _x15 _x19 _x5 _x1 _x13 _x9 _x14 _x6 _x7
  have h1 : ¬ p false 3 6 := fun t => c148 h _x3 _x1 _x7 _x13 _x20 t
  have h2 : ¬ p false 1 3 := fun t => c230 h _x6 _x3 t _x9 _x13 _x15
  exact c1666 h h2 _x12 h0 h1 _x5 _x10 _x14 _x19
theorem c10050 (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x7 : p false 1 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c10047 h t _x12 _x10 _x15 _x19 _x5 _x1 _x13 _x9 _x14 _x6 _x7
  have h1 : ¬ p false 0 3 := fun t => c10049 h t _x12 _x10 _x15 _x19 _x5 _x1 _x13 _x9 _x14 _x6 _x7 _x20
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c1671 h h1 _x12 h0 t _x5 _x10 _x14 _x19)
  exact c9702 h _x13 _x4 _x15 h1 _x7 _x1 _x14 _x19 _x9 _x12 _x6 h2 _x20
theorem c10051 (_x10 : ¬ p false 1 5) (_x4 : p false 0 4) (_x20 : p false 4 6) (_x15 : p false 2 6) (_x19 : ¬ p false 4 5) (_x5 : ¬ p false 0 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x6 : p false 0 6) (_x7 : p false 1 2) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c10050 h t _x10 _x4 _x15 _x19 _x5 _x1 _x13 _x9 _x14 _x6 _x7 _x20)
  have h1 : ¬ p false 0 3 := fun t => c234 h _x6 t h0 _x7 _x9 _x20
  have h2 : ¬ p false 3 6 := fun t => c250 h _x6 _x4 _x9 _x7 h0 t
  have h3 : ¬ p false 3 4 := fun t => c170 h _x6 _x1 _x9 t h0 _x15
  have h4 : ¬ p false 1 3 := fun t => c154 h _x6 _x1 t h0 _x13 _x20
  exact c1676 h h1 h4 h3 h2 _x5 _x10 _x14 _x19
theorem c10052 (_x37 : p true 3 4) (_x34 : ¬ p true 2 4) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 0 1 := fun t => c10043 h t _x34 h4 _x27 _x42 _x2 _x26 _x29
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c382 h h0 h6 h2 h1 t h3
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 5 := fun t => c384 h t h6 h2 h1 h9 h3
  have h11 : ¬ p true 1 2 := fun t => c10041 h t _x34 h4 _x27 _x42 _x2 _x26 _x29
  have h12 : ¬ p true 1 4 := fun t => c10042 h t h4 _x27 _x42 _x2 _x26 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h17 : ¬ p true 2 6 := fun t => c659 h _x26 h14 t h15 _x37 h16
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c1399 h h5 h11 h12 t _x27 h17 h8 _x42)
  have h20 : ¬ p true 0 4 := fun t => c99 h t h14 h4 h19 _x29 _x37
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h22 : ¬ p false 1 5 := fun t => c474 h h0 h21 h1 h2 t h3
  exact c10051 h h22 h21 h9 h18 h7 h10 h6 h1 h13 _x14 h0 h2
theorem c10053 (_x34 : ¬ p true 2 4) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 0 1 := fun t => c10043 h t _x34 h0 _x27 _x42 _x2 _x26 _x29
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : ¬ p true 3 4 := fun t => c10052 h t _x34 _x14 _x27 _x42 _x2 _x26 _x29
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h7)
  have h9 : ¬ p true 2 3 := fun t => c10046 h h7 t _x34 h0 _x27 _x42 _x2 _x26 _x29
  have h10 : ¬ p false 2 3 := fun t => c142 h h1 h6 h2 t h8 h4
  exact c12 h h10 h9
theorem c10054 (_x22 : p true 0 1) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10053 h t _x14 _x27 _x42 _x2 _x26 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h2 : ¬ p true 1 4 := fun t => c10042 h t h1 _x27 _x42 _x2 _x26 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : ¬ p true 3 4 := fun t => c41 h h6 _x22 _x29 t h7 h1
  have h10 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h0 h7
  have h11 : ¬ p true 3 5 := fun t => c45 h h6 _x22 _x29 t h7 h0
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c9902 h _x27 _x42 h0 t h9 h11 h10 _x22 h7 h8 _x26)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h9)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  exact c9813 h h4 h5 h13 h1 h3 h12 _x22 h14 _x26 _x29
theorem c10055 (_x28 : p true 1 2) (_x16 : p false 3 4) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 5 := fun t => c514 h _x6 _x1 _x9 _x16 t _x21
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h h0 t)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p false 2 3 := fun t => c142 h _x6 _x1 h2 t _x16 h4
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 0 3 := fun t => c107 h _x26 t _x29 _x28 _x34 h8
  have h10 : ¬ p true 1 6 := fun t => c319 h _x26 h6 _x28 t h7 h1
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h9)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : ¬ p false 2 6 := fun t => c152 h h11 _x1 h2 t h4 _x16
  have h14 : ¬ p false 1 5 := fun t => c562 h _x6 h11 _x16 _x9 t _x21
  have h15 : ¬ p false 4 5 := fun t => c548 h h11 _x1 h12 _x21 t _x16
  have h16 : ¬ p false 0 5 := fun t => c564 h t h11 _x16 _x9 h12 _x21
  have h17 : ¬ p false 2 4 := fun t => c244 h _x6 h11 _x16 t h2 h12
  exact c1521 h _x2 h5 h17 h13 h16 h14 h0 h15
theorem c10056 (_x24 : p true 0 3) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x34 : p true 2 4) (_x30 : ¬ p true 1 4) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x23 : p true 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : ¬ p true 1 5 := fun t => c97 h _x24 _x23 _x34 h1 t _x29
  have h4 : ¬ p true 2 6 := fun t => c699 h _x26 _x24 h0 t _x34 h1
  exact c1399 h _x22 _x28 _x30 h3 _x27 h4 h2 _x42
theorem c10057 (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c10054 h t _x14 _x27 _x42 _x2 _x26 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10053 h t _x14 _x27 _x42 _x2 _x26 _x29)
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h4 : ¬ p true 1 4 := fun t => c10042 h t h3 _x27 _x42 _x2 _x26 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c142 h h6 h1 h8 t _x16 h11
  have h13 : ¬ p false 3 5 := fun t => c514 h h6 h1 h5 _x16 t h7
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h16 : ¬ p true 1 2 := fun t => c10055 h t _x16 h1 h2 h5 h6 h7 _x2 _x26 _x29
  have h17 : ¬ p true 1 6 := fun t => c10044 h t h15 h14 h0 h16 h4 _x27 _x42 h9 _x26 _x29
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p true 0 3 := fun t => c10056 h t h16 h0 h2 h4 _x27 _x42 h9 _x26 _x29
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h19)
  have h21 : ¬ p false 2 6 := fun t => c152 h h20 h1 h8 t h11 _x16
  have h22 : ¬ p false 1 5 := fun t => c562 h h6 h20 _x16 h5 t h7
  have h23 : ¬ p false 4 5 := fun t => c548 h h20 h1 h18 h7 t _x16
  have h24 : ¬ p false 0 5 := fun t => c564 h t h20 _x16 h5 h18 h7
  have h25 : ¬ p false 2 4 := fun t => c244 h h6 h20 _x16 t h8 h18
  exact c1521 h _x2 h12 h25 h21 h24 h22 h13 h23
theorem c10058 (_x14 : ¬ p false 2 5) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h5 : ¬ p true 1 4 := fun t => c10042 h t h4 _x27 _x42 _x2 _x26 _x29
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10053 h t _x14 _x27 _x42 _x2 _x26 _x29)
  have h7 : ¬ p true 0 1 := fun t => c10054 h t _x14 _x27 _x42 _x2 _x26 _x29
  have h8 : ¬ p false 3 4 := fun t => c10057 h t _x14 _x27 _x42 _x2 _x26 _x29
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 2 6 := fun t => c659 h _x26 h0 t h1 h9 h2
  have h11 : ¬ p true 1 2 := fun t => c71 h _x26 h0 t _x29 h9 h2
  have h12 : ¬ p true 1 5 := fun t => c95 h _x26 h0 h6 h9 _x29 t
  exact c5483 h h10 _x27 h9 _x26 h11 h12 h6 h5 h3 h7 h0
theorem c10059 (_x30 : p true 1 4) (_x35 : ¬ p true 2 5) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10058 h t _x27 _x42 _x2 _x26 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p true 2 3 := fun t => c83 h _x26 h5 t _x29 _x30 h7
  have h11 : ¬ p true 3 5 := fun t => c7804 h h5 h7 _x26 _x29 _x30 t
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c690 h h2 t h12 h1 h0 h9
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c579 h _x26 h14 h6 t _x30 h7
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : p true 1 2 := Classical.byContradiction (fun t => c1589 h t h10 _x34 _x35 _x27 h15 h8 _x42)
  have h18 : ¬ p false 3 4 := fun t => c754 h h16 h4 h0 t h12 h3
  have h19 : ¬ p true 3 4 := fun t => c71 h _x26 h5 h17 _x29 t h7
  exact c16 h h18 h19
theorem c10060 (_x38 : p true 3 5) (_x8 : ¬ p false 1 3) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p false 2 3 := fun t => c5792 h t _x29 _x38 h2
  have h6 : ¬ p true 2 6 := fun t => c661 h h0 h2 t h3 _x38 h4
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c984 h _x1 _x2 _x4 _x5 _x8 h5 t _x18)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  exact c786 h _x9 h1 h8 _x21 h7 _x16
theorem c10061 (_x37 : ¬ p true 3 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x30 : ¬ p true 1 4) (_x35 : ¬ p true 2 5) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x14 : p false 2 5) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c4 h _x4 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 3 6 := fun t => c774 h h1 h3 _x14 h2 t h8
  have h10 : ¬ p false 1 3 := fun t => c776 h t h3 _x14 h2 h7 h8
  have h11 : ¬ p true 3 5 := fun t => c10060 h t h10 h9 h8 _x4 _x5 h1 _x1 h2 _x2 _x26 _x29
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c1787 h _x30 _x34 _x37 h6 t _x35 h11 _x42)
  have h14 : ¬ p false 2 3 := fun t => c748 h h1 h3 t h12 h2 h7
  have h15 : ¬ p true 2 3 := fun t => c85 h h0 h4 t _x29 h13 h5
  exact c12 h h14 h15
theorem c10062 (_x16 : p false 3 4) (_x10 : p false 1 5) (_x15 : p false 2 6) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c786 h _x9 _x7 _x15 _x21 t _x16
  have h1 : ¬ p false 2 3 := fun t => c836 h _x10 _x9 _x16 t _x15 _x21
  exact c9072 h _x16 _x5 _x2 h1 _x9 _x4 h0 _x1 _x14 _x15 _x10 _x20
theorem c10063 (_x12 : ¬ p false 2 3) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x5 : ¬ p false 0 5) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x14 : p false 2 5) (_x21 : p false 5 6) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c8442 h _x16 _x2 _x5 _x9 _x14 _x4 _x1 _x12 t _x21 _x13)
  have h1 : ¬ p false 1 3 := fun t => c764 h t _x7 _x13 _x20 _x21 h0
  have h2 : ¬ p false 3 6 := fun t => c768 h _x9 _x7 _x14 h0 t _x20
  exact c985 h _x1 _x2 _x4 _x5 h1 _x12 _x16 h2
theorem c10064 (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c10058 h t _x27 _x42 _x2 _x26 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p true 2 5 := fun t => c10043 h h10 _x34 t _x27 _x42 _x2 _x26 _x29
  have h12 : ¬ p true 1 4 := fun t => c10059 h t h11 _x34 _x27 _x42 _x2 _x26 _x29
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p true 1 2 := fun t => c10033 h _x34 h12 _x27 h11 h1 t h5 _x26 _x29
  have h15 : ¬ p false 0 5 := fun t => c494 h h2 t h1 h4 h13 h9
  have h16 : ¬ p false 0 4 := fun t => c466 h h2 t h13 h4 h1 h3
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c10061 h t h16 h15 h12 h11 _x1 _x34 h1 _x42 _x2 _x26 _x29)
  have h18 : ¬ p true 2 6 := fun t => c659 h _x26 h5 t h6 h17 h7
  have h19 : ¬ p true 1 6 := fun t => c539 h _x26 h10 t h6 h17 h7
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c1589 h h14 t _x34 h11 _x27 h19 h8 _x42)
  have h22 : ¬ p true 1 5 := fun t => c69 h h5 h10 t h7 h17 h21
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  have h24 : ¬ p false 3 4 := fun t => c10062 h t h23 h20 h16 h15 h13 _x1 h1 h3 h4 _x2 h9
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c10063 h t h24 h16 h15 h13 _x1 h0 h1 h3 h4 _x2 h9)
  have h26 : ¬ p true 3 5 := fun t => c5792 h h25 _x29 t h5
  have h27 : ¬ p false 3 5 := fun t => c748 h h13 h4 h25 t h3 h9
  exact c17 h h27 h26
theorem c10065 (_x34 : ¬ p true 2 4) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c10058 h t _x27 _x42 _x2 _x26 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c10064 h t _x34 _x27 _x42 _x2 _x26 _x29)
  have h5 : ¬ p false 1 4 := fun t => c394 h h1 h4 t h3 h0 h2
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : ¬ p true 2 5 := fun t => c10042 h h6 t _x27 _x42 _x2 _x26 _x29
  exact c10059 h h6 h7 _x34 _x27 _x42 _x2 _x26 _x29
theorem c10066 (_x16 : p false 3 4) (_x22 : p true 0 1) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10065 h t _x27 _x42 _x2 _x26 _x29)
  have h3 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h2 h1
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 3 5 := fun t => c45 h h8 _x22 _x29 t h1 h2
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 1 4 := fun t => c748 h t h5 h4 h10 h0 h7
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c10058 h t _x27 _x42 _x2 _x26 _x29)
  have h13 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h15 : ¬ p false 0 4 := fun t => c714 h h13 t _x16 h4 h12 h0
  have h16 : ¬ p false 1 3 := fun t => c776 h t h5 h12 h0 h7 _x16
  have h17 : ¬ p false 0 5 := fun t => c730 h h13 t h12 h4 _x16 h7
  have h18 : ¬ p false 1 6 := fun t => c766 h t h5 h12 h10 _x16 h7
  have h19 : ¬ p false 1 5 := fun t => c744 h t h5 h4 _x16 h7 h0
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c882 h _x2 t h15 h17 h16 h11 h19 h18)
  have h22 : ¬ p true 3 4 := fun t => c185 h h8 _x22 h20 h14 t h2
  exact c9919 h h22 h5 _x42 h12 _x2 h11 h21 _x22 h10 _x26 _x29
theorem c10067 (_x1 : ¬ p false 0 1) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10065 h t _x27 _x42 _x2 _x26 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p true 2 3 := fun t => c35 h _x26 h9 _x29 t h0 h6
  have h11 : ¬ p true 3 5 := fun t => c45 h h4 h9 _x29 t h6 h0
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : ¬ p false 1 4 := fun t => c748 h t h3 h12 h13 h2 h8
  have h15 : ¬ p false 3 4 := fun t => c10066 h t h9 _x27 _x42 _x2 _x26 _x29
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c95 h _x26 h4 h0 h16 _x29 t
  have h18 : ¬ p true 1 6 := fun t => c539 h _x26 h9 t h5 h16 h6
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : ¬ p false 0 3 := fun t => c354 h h1 t h12 h3 h19 h2
  have h22 : ¬ p false 0 5 := fun t => c380 h h1 t h13 h12 h3 h20
  have h23 : ¬ p false 4 5 := fun t => c746 h h20 h3 h12 h13 t h8
  have h24 : ¬ p false 2 4 := fun t => c854 h h20 h19 h13 h12 t h8
  exact c1036 h _x1 _x2 h21 h22 h14 h24 h15 h23
theorem c10068 (_x30 : p true 1 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 2 3 := fun t => c83 h _x26 h1 t _x29 _x30 h2
  have h4 : ¬ p true 3 5 := fun t => c7804 h h1 h2 _x26 _x29 _x30 t
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  exact c262 h _x6 _x1 h0 h5 h6 _x21
theorem c10071 (_x16 : p false 3 4) (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10067 h t _x27 _x42 _x2 _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c10068 h t h2 h1 h0 _x2 _x26 _x29
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10058 h t _x27 _x42 _x2 _x26 _x29)
  have h9 : ¬ p false 0 4 := fun t => c388 h t h2 h7 h8 h0 h6
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h9 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10065 h t _x27 _x42 _x2 _x26 _x29)
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h15 : ¬ p false 2 3 := fun t => c142 h h1 h2 h7 t _x16 h6
  have h16 : ¬ p false 3 5 := fun t => c514 h h1 h2 h4 _x16 t h0
  have h17 : ¬ p true 1 2 := fun t => c10055 h t _x16 h2 h11 h4 h1 h0 _x2 _x26 _x29
  have h18 : ¬ p true 0 1 := fun t => c10066 h _x16 t _x27 _x42 _x2 _x26 _x29
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h16 t)
  have h21 : ¬ p true 1 5 := fun t => c85 h h10 h12 h19 _x29 t h14
  have h22 : ¬ p true 2 6 := fun t => c661 h h10 h12 t h13 h20 h14
  exact c1399 h h18 h17 h3 h21 _x27 h22 h5 _x42
theorem c10072 (_x27 : ¬ p true 0 6) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10065 h t _x27 _x42 _x2 _x26 _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c10067 h t _x27 _x42 _x2 _x26 _x29)
  have h9 : ¬ p true 1 4 := fun t => c10068 h t h8 h6 h0 _x2 _x26 _x29
  have h10 : ¬ p false 3 4 := fun t => c10071 h t _x27 _x42 _x2 _x26 _x29
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c16 h h10 t)
  have h12 : ¬ p true 2 6 := fun t => c659 h _x26 h2 t h3 h11 h4
  have h13 : ¬ p true 1 2 := fun t => c71 h _x26 h2 t _x29 h11 h4
  have h14 : ¬ p true 1 5 := fun t => c95 h _x26 h2 h7 h11 _x29 t
  have h15 : p true 0 1 := Classical.byContradiction (fun t => c5483 h h12 _x27 h11 _x26 h13 h14 h7 h9 h5 t h2)
  have h16 : ¬ p true 2 3 := fun t => c35 h _x26 h15 _x29 t h7 h4
  have h17 : ¬ p true 3 5 := fun t => c45 h h2 h15 _x29 t h4 h7
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h17)
  exact c262 h h6 h8 h1 h18 h19 h0
theorem c10073 (_x35 : p true 2 5) (_x16 : p false 3 4) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x13 : p false 2 4) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10072 h t _x42 _x2 _x26 _x29)
  have h4 : ¬ p true 1 4 := fun t => c619 h h3 _x26 h1 t _x29 h2
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c331 h h3 h8 _x35 t _x29 h2
  have h12 : ¬ p true 2 6 := fun t => c283 h _x26 h0 _x29 h2 t _x35
  have h13 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : ¬ p false 2 3 := fun t => c744 h h13 h7 t _x16 h10 h6
  have h16 : ¬ p false 3 6 := fun t => c756 h h13 h7 _x13 _x16 t h6
  have h17 : ¬ p false 0 4 := fun t => c474 h _x6 t _x13 h7 h13 h6
  have h18 : ¬ p false 0 5 := fun t => c490 h _x6 t h13 h7 _x13 h10
  have h19 : ¬ p false 1 3 := fun t => c804 h h13 t _x16 _x13 h14 h6
  have h20 : ¬ p false 3 5 := fun t => c786 h h5 h7 h14 h6 t _x16
  exact c984 h _x1 _x2 h17 h18 h19 h15 h20 h16
theorem c10074 (_x16 : p false 3 4) (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10072 h t _x42 _x2 _x26 _x29)
  have h4 : ¬ p true 1 4 := fun t => c619 h h3 _x26 h1 t _x29 h2
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p true 2 5 := fun t => c10073 h t _x16 _x6 _x1 h0 _x42 _x2 _x26 _x29
  have h12 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h13 : ¬ p false 0 5 := fun t => c494 h _x6 t h12 h7 h5 h10
  have h14 : ¬ p false 0 4 := fun t => c466 h _x6 t h5 h7 h12 h6
  have h15 : ¬ p false 3 6 := fun t => c774 h h5 h7 h12 h6 t _x16
  have h16 : ¬ p false 1 3 := fun t => c776 h t h7 h12 h6 h10 _x16
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c10061 h t h14 h13 h4 h11 _x1 _x34 h12 _x42 _x2 _x26 _x29)
  have h18 : ¬ p true 3 5 := fun t => c10060 h t h16 h15 _x16 h14 h13 h5 _x1 h6 _x2 _x26 _x29
  have h19 : ¬ p true 2 6 := fun t => c659 h _x26 h8 t h2 h17 h1
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  exact c786 h h5 h7 h21 h6 h20 _x16
theorem c10075 (_x6 : p false 0 6) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10072 h t _x42 _x2 _x26 _x29)
  have h4 : ¬ p true 1 4 := fun t => c619 h h3 _x26 h1 t _x29 h2
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c10074 h t _x6 _x1 _x34 _x42 _x2 _x26 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c651 h h3 h8 t h1 h12 h2
  have h14 : ¬ p true 1 6 := fun t => c621 h h3 _x26 h1 h12 _x29 t
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : ¬ p false 0 5 := fun t => c494 h _x6 t h15 h7 h5 h10
  have h18 : ¬ p false 0 4 := fun t => c466 h _x6 t h5 h7 h15 h6
  have h19 : p false 2 3 := Classical.byContradiction (fun t => c10063 h t h11 h18 h17 h5 _x1 h0 h15 h6 h7 _x2 h10)
  have h20 : ¬ p false 3 5 := fun t => c826 h h16 h5 h0 h19 t h6
  have h21 : ¬ p true 3 5 := fun t => c5792 h h19 _x29 t h8
  exact c17 h h20 h21
theorem c10076 (_x16 : p false 3 4) (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 6 := fun t => c10075 h t _x1 _x34 _x42 _x2 _x26 _x29
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h0 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10072 h t _x42 _x2 _x26 _x29)
  have h7 : ¬ p true 1 4 := fun t => c619 h h6 _x26 h4 t _x29 h5
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h13 : ¬ p false 2 6 := fun t => c786 h h8 h10 t h9 h1 _x16
  have h14 : ¬ p false 1 6 := fun t => c754 h t h10 h3 _x16 h1 h9
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h17 : ¬ p true 3 4 := fun t => c659 h _x26 h11 h15 h5 t h4
  have h18 : ¬ p true 1 5 := fun t => c343 h _x26 h11 h15 h5 _x29 t
  have h19 : ¬ p true 2 5 := fun t => c283 h _x26 h2 _x29 h5 h15 t
  have h20 : ¬ p true 3 5 := fun t => c339 h _x26 h11 h15 h16 _x29 t
  exact c1787 h h7 _x34 h17 h12 h18 h19 h20 _x42
theorem c10077 (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10072 h t _x42 _x2 _x26 _x29)
  have h4 : ¬ p true 1 4 := fun t => c619 h h3 _x26 h1 t _x29 h2
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h12 : ¬ p false 0 6 := fun t => c10075 h t _x1 _x34 _x42 _x2 _x26 _x29
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h12 _x29)
  have h14 : ¬ p false 2 3 := fun t => c748 h h5 h7 t h13 h6 h10
  have h15 : ¬ p false 1 3 := fun t => c764 h t h7 h0 h10 h6 h13
  have h16 : ¬ p false 3 4 := fun t => c10076 h t _x1 _x34 _x42 _x2 _x26 _x29
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 2 6 := fun t => c659 h _x26 h8 t h2 h17 h1
  have h19 : ¬ p true 2 5 := fun t => c651 h h3 h8 t h1 h17 h2
  have h20 : ¬ p true 1 5 := fun t => c531 h h3 h11 t h1 h17 h2
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h23 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h24 : ¬ p false 3 6 := fun t => c768 h h5 h7 h22 h13 t h10
  have h25 : ¬ p false 0 4 := fun t => c8995 h h7 _x2 h5 h14 h13 t h21 h22 h23 h10
  exact c980 h _x1 _x2 h25 h12 h15 h14 h16 h24
theorem c10078 (_x6 : p false 0 6) (_x16 : p false 3 4) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10077 h t _x34 _x42 _x2 _x26 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10072 h t _x42 _x2 _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c619 h h4 _x26 h2 t _x29 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 2 5 := fun t => c394 h _x6 h0 h6 h1 t h7
  have h13 : ¬ p false 2 3 := fun t => c142 h _x6 h0 h8 t _x16 h11
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h16 : ¬ p true 1 5 := fun t => c331 h h4 h9 h14 t _x29 h3
  have h17 : ¬ p true 0 4 := fun t => c723 h h4 t h2 h14 h15 h3
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  exact c474 h _x6 h19 h1 h8 h18 h7
theorem c10079 (_x16 : p false 3 4) (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10077 h t _x34 _x42 _x2 _x26 _x29)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 0 6 := Classical.byContradiction (fun t => c10072 h t _x42 _x2 _x26 _x29)
  have h5 : ¬ p true 1 4 := fun t => c619 h h4 _x26 h2 t _x29 h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h5)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c10078 h t _x16 _x34 _x42 _x2 _x26 _x29
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h12 _x29)
  have h14 : ¬ p false 0 3 := fun t => c524 h t h0 h6 h11 h7 h13
  have h15 : ¬ p false 2 6 := fun t => c786 h h6 h8 t h7 h13 _x16
  have h16 : ¬ p false 1 6 := fun t => c754 h t h8 h1 _x16 h13 h7
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h15 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h20 : ¬ p true 3 4 := fun t => c659 h _x26 h9 h18 h3 t h2
  have h21 : ¬ p true 1 5 := fun t => c343 h _x26 h9 h18 h3 _x29 t
  have h22 : ¬ p true 3 5 := fun t => c339 h _x26 h9 h18 h19 _x29 t
  have h23 : ¬ p true 2 5 := fun t => c353 h _x26 h17 _x29 h19 h18 t
  exact c1787 h h5 _x34 h20 h10 h21 h23 h22 _x42
theorem c10080 (_x34 : ¬ p true 2 4) (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10072 h t _x42 _x2 _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c619 h h2 _x26 h0 t _x29 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c10077 h t _x34 _x42 _x2 _x26 _x29)
  have h12 : ¬ p false 3 4 := fun t => c10079 h t _x34 _x42 _x2 _x26 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 2 5 := fun t => c651 h h2 h7 t h0 h13 h1
  have h15 : ¬ p true 1 6 := fun t => c621 h h2 _x26 h0 h13 _x29 t
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 0 6 := fun t => c394 h t h11 h4 h10 h16 h5
  have h19 : ¬ p false 0 4 := fun t => c388 h t h11 h6 h16 h5 h9
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h18 _x29)
  have h21 : ¬ p false 2 3 := fun t => c748 h h4 h6 t h20 h5 h9
  have h22 : ¬ p false 3 6 := fun t => c768 h h4 h6 h16 h20 t h9
  exact c9166 h h10 h19 h21 h22 h12 h18 _x2 h11 h20 h16 h17 h9
theorem c10081 (_x42 : ¬ p true 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h4 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c10072 h t _x42 _x2 _x26 _x29)
  have h8 : ¬ p true 1 4 := fun t => c619 h h7 _x26 h3 t _x29 h2
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10080 h t _x42 _x2 _x26 _x29)
  have h11 : ¬ p true 3 5 := fun t => c639 h h7 h1 h10 h3 t h2
  have h12 : ¬ p true 2 3 := fun t => c739 h h7 _x26 h3 h10 t h2
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  exact c748 h h9 h0 h14 h13 h6 h5
theorem c10082 (_x6 : p false 0 6) (_x22 : p true 0 1) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h3 : ¬ p true 2 5 := fun t => c285 h h0 _x22 _x29 h1 h2 t
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 h1 h2 h5
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h9 : ¬ p false 1 4 := fun t => c466 h _x6 h7 t h8 h4 _x21
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h11 : ¬ p true 3 4 := fun t => c517 h _x26 _x22 h10 t h1 h2
  have h12 : ¬ p true 2 3 := fun t => c83 h _x26 h0 t _x29 h10 h5
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h11)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  exact c714 h _x6 h7 h13 h14 h4 _x21
theorem c10083 (_x22 : p true 0 1) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : ¬ p true 2 5 := fun t => c285 h h2 _x22 _x29 h3 h0 t
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c10082 h t _x22 _x21 _x2 _x26 _x29
  have h10 : p true 0 6 := Classical.byContradiction (fun t => c6 h h9 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h9 _x29)
  have h12 : ¬ p true 1 4 := fun t => c619 h h10 _x26 h4 t _x29 h3
  have h13 : ¬ p true 3 4 := fun t => c503 h h10 _x22 _x29 t h4 h0
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h15 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h13)
  have h16 : ¬ p false 2 3 := fun t => c748 h h14 h1 t h11 _x21 h6
  have h17 : ¬ p false 1 6 := fun t => c766 h t h1 h8 h11 h15 h6
  have h18 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  exact c325 h _x26 h2 h18 _x29 h19 h0
theorem c10084 (_x16 : p false 3 4) (_x6 : p false 0 6) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c10083 h t _x21 _x2 _x26 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h0)
  have h2 : ¬ p true 1 4 := fun t => c10068 h t h1 _x6 _x21 _x2 _x26 _x29
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h2)
  have h4 : ¬ p false 2 5 := fun t => c394 h _x6 h1 h3 _x13 t _x21
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h6 : ¬ p false 4 5 := fun t => c382 h _x6 h1 h5 _x13 t _x21
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 0 5 := fun t => c384 h t h1 h5 _x13 h8 _x21
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h14 : ¬ p false 2 3 := fun t => c142 h _x6 h1 h5 t _x16 h8
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : ¬ p true 0 4 := fun t => c633 h t h11 h15 h12 h10 h13
  have h17 : ¬ p true 1 6 := fun t => c325 h _x26 h11 h15 _x29 t h10
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 1 5 := fun t => c474 h _x6 h18 _x13 h5 t _x21
  have h21 : ¬ p false 0 3 := fun t => c244 h _x6 t _x16 _x13 h5 h19
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10 h h20 t)
  have h23 : ¬ p false 2 6 := fun t => c10047 h _x16 h14 h20 t h6 h9 h1 _x13 h3 h4 _x6 h5
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  have h25 : ¬ p true 2 6 := fun t => c345 h h24 h11 t h10 h22 _x29
  exact c15 h h23 h25
theorem c10085 (_x6 : p false 0 6) (_x21 : p false 5 6) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h3 : ¬ p true 0 1 := fun t => c10083 h t _x21 _x2 _x26 _x29
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p false 0 5 := fun t => c384 h t h4 h2 _x13 h1 _x21
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h10 : ¬ p false 4 5 := fun t => c382 h _x6 h4 h2 _x13 t _x21
  have h11 : ¬ p true 1 4 := fun t => c10068 h t h4 _x6 _x21 _x2 _x26 _x29
  have h12 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h11)
  have h13 : ¬ p false 2 5 := fun t => c394 h _x6 h4 h12 _x13 t _x21
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h15 : ¬ p false 3 4 := fun t => c10084 h t _x6 _x21 _x13 _x2 _x26 _x29
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 2 6 := fun t => c659 h _x26 h7 t h8 h16 h9
  have h18 : ¬ p true 0 4 := fun t => c655 h t h7 h14 h6 h8 h16
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h21 : ¬ p false 1 5 := fun t => c414 h h20 h4 t _x21 h19 _x13
  exact c10051 h h21 h20 h1 h19 h10 h5 h4 _x13 h12 h13 _x6 h2
theorem c10086 (_x21 : p false 5 6) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h4 : ¬ p true 1 2 := fun t => c313 h _x26 h1 t _x29 h2 h3
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p true 0 1 := fun t => c10083 h t _x21 _x2 _x26 _x29
  have h10 : ¬ p false 0 6 := fun t => c10085 h t _x21 h0 _x2 _x26 _x29
  have h11 : p true 0 6 := Classical.byContradiction (fun t => c6 h h10 t)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h10 _x29)
  have h13 : ¬ p true 1 4 := fun t => c619 h h11 _x26 h6 t _x29 h2
  have h14 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h13)
  have h15 : ¬ p false 2 3 := fun t => c748 h h14 h5 t h12 _x21 h8
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c633 h t h1 h16 h2 h3 h6
  have h18 : ¬ p true 1 6 := fun t => c325 h _x26 h1 h16 _x29 t h3
  have h19 : ¬ p true 3 4 := fun t => c623 h h11 h1 h16 t h6 h3
  have h20 : ¬ p true 1 5 := fun t => c323 h h11 h1 h16 _x29 t h3
  exact c1300 h h9 h4 h20 h18 h17 _x34 h19 h7
theorem c10088 (_x33 : p true 2 3) (_x22 : p true 0 1) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h3 : ¬ p true 2 5 := fun t => c285 h h0 _x22 _x29 h1 h2 t
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 h1 h2 h5
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p true 1 6 := fun t => c325 h _x26 h0 _x33 _x29 t h2
  have h9 : ¬ p true 1 5 := fun t => c297 h h0 _x22 t h2 h1 _x33
  have h10 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  exact c478 h _x6 h7 _x13 h4 h11 h10
theorem c10089 (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x5 : ¬ p false 0 5) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x2 : ¬ p false 0 2) : False := by
  have h0 : ¬ p false 1 6 := fun t => c260 h _x6 _x4 _x16 _x12 _x7 t
  have h1 : ¬ p false 2 6 := fun t => c718 h _x6 _x4 _x16 _x17 _x14 t
  exact c1130 h _x1 _x2 _x3 _x5 h0 h1 _x18 _x21
theorem c10090 (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 2 3 := fun t => c10088 h t h2 _x6 h1 _x2 _x26 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : ¬ p true 3 5 := fun t => c5792 h h4 _x29 t h0
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h9 : ¬ p true 2 5 := fun t => c285 h h0 h2 _x29 h7 h8 t
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h12 : ¬ p true 0 4 := fun t => c513 h t h2 _x29 h7 h8 h11
  have h13 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h14 : ¬ p false 5 6 := fun t => c10086 h t _x34 _x2 _x26 _x29
  have h15 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h16 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h16)
  have h18 : ¬ p false 0 5 := fun t => c494 h _x6 t h10 h15 _x9 h17
  have h19 : ¬ p false 0 3 := fun t => c234 h _x6 t h4 h15 _x9 h17
  have h20 : ¬ p false 3 6 := fun t => c250 h _x6 h13 _x9 h15 h4 t
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h22 : ¬ p false 3 4 := fun t => c10089 h t h20 h19 h18 h6 h4 h10 h13 _x1 _x6 h14 h15 _x2
  have h23 : p true 3 4 := Classical.byContradiction (fun t => c16 h h22 t)
  have h24 : ¬ p true 2 6 := fun t => c659 h _x26 h0 t h7 h23 h11
  have h25 : ¬ p true 1 6 := fun t => c549 h h21 h2 t h8 h11 h23
  have h26 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h24)
  have h27 : p false 4 5 := Classical.byContradiction (fun t => c5558 h h13 h16 h25 h22 h10 h8 _x34 t h2 h15 h4 _x29 h0)
  exact c724 h _x6 h13 h27 h6 h4 h26
theorem c10091 (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 2 5 := fun t => c285 h h2 h7 _x29 h3 h1 t
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h10 : ¬ p true 2 3 := fun t => c10088 h t h7 _x6 h0 _x2 _x26 _x29
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p true 3 5 := fun t => c5792 h h11 _x29 t h2
  have h13 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h12)
  have h14 : ¬ p false 1 4 := fun t => c10090 h t _x1 _x6 _x34 _x2 _x26 _x29
  have h15 : ¬ p false 0 3 := fun t => c690 h _x6 t h13 h9 h0 h6
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h15 t)
  exact c521 h h17 h7 h16 h4 h1 h3
theorem c10092 (_x5 : ¬ p false 0 5) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 3 := fun t => c158 h _x6 _x1 t _x16 _x13 _x15
  have h1 : ¬ p false 3 6 := fun t => c146 h _x6 _x1 _x7 _x13 _x16 t
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c9582 h _x16 t _x21 _x5 _x7 _x14 _x15 _x12 _x4 _x6 _x1 _x20)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c1678 h _x3 h0 _x12 h1 _x5 _x14 t _x21)
  exact c410 h _x6 _x1 h2 h3 _x13 _x15
theorem c10093 (_x15 : p false 2 6) (_x16 : p false 3 4) (_x14 : ¬ p false 2 5) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c244 h _x6 t _x16 _x13 _x7 _x11
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c10092 h t _x15 h0 _x16 _x14 _x4 _x12 _x1 _x6 _x21 _x13 _x7 _x20)
  have h2 : ¬ p false 4 5 := fun t => c500 h _x6 h1 t _x13 _x7 _x11
  exact c7722 h _x7 _x14 _x1 h2 _x12 _x15 _x20 _x16 _x4 h1 h0 _x13 _x6
theorem c10094 (_x36 : p true 2 6) (_x22 : ¬ p true 0 1) (_x32 : ¬ p true 1 6) (_x25 : ¬ p true 0 4) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h3 : ¬ p true 1 2 := fun t => c313 h _x26 h0 t _x29 h1 h2
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : ¬ p true 3 4 := fun t => c659 h _x26 h0 _x36 h1 t h4
  have h7 : ¬ p true 1 5 := fun t => c343 h _x26 h0 _x36 h1 _x29 t
  exact c1300 h _x22 h3 h7 _x32 _x25 _x34 h6 h5
theorem c10095 (_x3 : ¬ p false 0 3) (_x19 : ¬ p false 4 5) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c10093 h _x15 t _x14 _x11 _x4 _x12 _x1 _x6 _x21 _x13 _x7 _x20
  have h1 : ¬ p false 3 6 := fun t => c9702 h _x13 _x4 _x15 _x3 _x7 _x1 _x14 _x19 _x9 _x12 _x6 t _x20
  exact c8208 h h0 _x21 _x12 _x11 _x6 _x9 _x3 _x19 _x15 h1 _x13 _x4
theorem c10096 (_x10 : p false 1 5) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 3 4 := fun t => c10093 h _x15 t _x14 _x11 _x4 _x12 _x1 _x6 _x21 _x13 _x7 _x20
  have h1 : ¬ p false 4 5 := fun t => c410 h _x6 _x1 _x10 t _x13 _x15
  have h2 : ¬ p false 0 5 := fun t => c490 h _x6 t _x10 _x7 _x13 _x20
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c10095 h t h1 _x14 _x15 _x11 _x4 _x12 _x9 _x1 _x6 _x21 _x13 _x7 _x20)
  have h4 : ¬ p false 1 3 := fun t => c232 h _x4 h3 t _x11 _x15 _x13
  have h5 : ¬ p false 3 6 := fun t => c148 h h3 _x1 _x7 _x13 _x20 t
  exact c1663 h h4 _x12 h0 h5 h2 _x14 h1 _x21
theorem c10097 (_x19 : p false 4 5) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x7 : p false 1 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c10096 h t _x14 _x15 _x11 _x4 _x12 _x9 _x1 _x6 _x21 _x13 _x7 _x20
  have h1 : ¬ p false 3 4 := fun t => c10093 h _x15 t _x14 _x11 _x4 _x12 _x1 _x6 _x21 _x13 _x7 _x20
  have h2 : ¬ p false 0 5 := fun t => c418 h t _x1 _x11 _x15 _x13 _x19
  have h3 : ¬ p false 3 6 := fun t => c9583 h t _x9 _x13 h0 _x7 _x14 _x15 _x4 _x1 _x19 _x20
  exact c9605 h _x12 h1 h3 h2 _x21 h0 _x7 _x14 _x13 _x6 _x20
theorem c10098 (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x20 : p false 4 6) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x7 : p false 1 2) : False := by
  have h0 : ¬ p false 1 5 := fun t => c10096 h t _x14 _x15 _x11 _x4 _x12 _x9 _x1 _x6 _x21 _x13 _x7 _x20
  have h1 : ¬ p false 4 5 := fun t => c10097 h t _x14 _x15 _x11 _x4 _x12 _x9 _x1 _x6 _x21 _x13 _x7 _x20
  have h2 : ¬ p false 0 3 := fun t => c7944 h t _x12 _x14 h1 _x11 _x21 _x4 _x15 h0 _x20 _x7 _x13 _x6
  exact c10095 h h2 h1 _x14 _x15 _x11 _x4 _x12 _x9 _x1 _x6 _x21 _x13 _x7 _x20
theorem c10099 (_x16 : p false 3 4) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x13 : p false 2 4) (_x7 : p false 1 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c146 h _x6 _x1 _x7 _x13 _x16 t
  have h1 : ¬ p false 0 3 := fun t => c244 h _x6 t _x16 _x13 _x7 _x11
  have h2 : ¬ p false 1 3 := fun t => c158 h _x6 _x1 t _x16 _x13 _x15
  exact c8209 h _x10 h2 _x21 _x12 _x11 _x9 h1 _x19 _x15 h0 _x4
theorem c10100 (_x3 : ¬ p false 0 3) (_x16 : ¬ p false 3 4) (_x19 : ¬ p false 4 5) (_x10 : ¬ p false 1 5) (_x5 : ¬ p false 0 5) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x4 : p false 0 4) (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x6 : p false 0 6) (_x21 : ¬ p false 5 6) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x40 : p true 4 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1669 h _x3 _x12 _x16 t _x5 _x10 _x19 _x21)
  exact c9719 h _x4 _x15 _x1 _x5 _x7 _x3 _x14 _x19 _x9 _x12 _x23 _x6 h0 _x40 _x29
theorem c10101 (_x12 : ¬ p false 2 3) (_x9 : p false 1 4) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10091 h t _x6 _x34 _x2 _x26 _x29)
  have h1 : ¬ p false 5 6 := fun t => c10086 h t _x34 _x2 _x26 _x29
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : ¬ p true 0 4 := fun t => c633 h t h5 h10 h6 h3 h7
  have h12 : ¬ p true 1 6 := fun t => c325 h _x26 h5 h10 _x29 t h3
  have h13 : ¬ p true 0 1 := fun t => c10088 h h10 t _x6 h2 _x2 _x26 _x29
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h16 : ¬ p true 2 6 := fun t => c10094 h t h13 h12 h11 _x34 _x2 _x26 _x29
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c10098 h t h17 h9 h15 h14 _x12 _x9 h0 _x6 h1 h2 h4)
  have h19 : ¬ p false 0 5 := fun t => c402 h t h0 _x9 h9 h17 h18
  have h20 : ¬ p false 1 5 := fun t => c408 h h14 h0 t h18 h17 h9
  have h21 : ¬ p false 4 5 := fun t => c420 h h14 h0 h15 h17 h18 t
  have h22 : ¬ p false 3 4 := fun t => c10099 h t h21 h20 h17 h15 h14 _x12 _x9 h0 _x6 h1 h2 h4
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c10100 h t h22 h21 h20 h19 h18 h17 h14 _x12 _x9 h0 _x6 h1 h4 h5 h7 _x29)
  have h24 : ¬ p false 1 3 := fun t => c232 h h14 h23 t h15 h17 h2
  have h25 : ¬ p false 3 6 := fun t => c148 h h23 h0 h4 h2 h9 t
  exact c1664 h h24 _x12 h22 h25 h19 h20 h21 h1
theorem c10102 (_x9 : p false 1 4) (_x6 : p false 0 6) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10091 h t _x6 _x34 _x2 _x26 _x29)
  have h1 : ¬ p false 5 6 := fun t => c10086 h t _x34 _x2 _x26 _x29
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c10101 h t _x9 _x6 _x34 _x2 _x26 _x29)
  have h10 : ¬ p true 3 5 := fun t => c5792 h h9 _x29 t h4
  have h11 : ¬ p false 1 3 := fun t => c154 h _x6 h0 t h9 h2 h8
  have h12 : ¬ p false 3 4 := fun t => c142 h _x6 h0 h3 h9 t h8
  have h13 : ¬ p false 3 6 := fun t => c166 h _x6 h0 _x9 h2 h9 t
  have h14 : ¬ p false 0 3 := fun t => c234 h _x6 t h9 h3 _x9 h8
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h17 : ¬ p false 0 5 := fun t => c46 h t h0 _x9 h2 h9 h15
  have h18 : ¬ p true 2 6 := fun t => c659 h _x26 h4 t h5 h16 h6
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c5475 h h17 t h1 h11 h12 h14 _x6 h13 h8 h0 h3)
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  exact c846 h h19 _x9 h8 h20 h9 h15
theorem c10103 (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c10086 h t _x34 _x2 _x26 _x29
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h5 : ¬ p true 1 2 := fun t => c313 h _x26 h2 t _x29 h3 h4
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p false 0 1 := Classical.byContradiction (fun t => c10091 h t h10 _x34 _x2 _x26 _x29)
  have h12 : ¬ p false 1 4 := fun t => c10102 h t h10 _x34 _x2 _x26 _x29
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 0 4 := fun t => c589 h _x26 t h13 _x29 h3 h4
  have h15 : ¬ p true 2 3 := fun t => c83 h _x26 h2 t _x29 h13 h7
  have h16 : ¬ p true 3 5 := fun t => c7804 h h2 h7 _x26 _x29 h13 t
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h15)
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h16)
  have h20 : ¬ p false 4 5 := fun t => c8196 h h18 t h11 h2 h3 h6 h17 _x29
  have h21 : ¬ p false 1 5 := fun t => c62 h h17 h11 t h19 h18 h1
  have h22 : ¬ p false 1 3 := fun t => c154 h h10 h11 t h18 h1 h9
  have h23 : ¬ p false 3 4 := fun t => c142 h h10 h11 h6 h18 t h9
  have h24 : ¬ p false 3 6 := fun t => c144 h h17 h11 h6 h18 t h9
  have h25 : ¬ p false 0 5 := fun t => c734 h h10 t h19 h18 h1 h9
  have h26 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h27 : p false 0 3 := Classical.byContradiction (fun t => c1674 h t h22 h23 h24 h25 h21 h20 h0)
  have h28 : p true 3 4 := Classical.byContradiction (fun t => c16 h h23 t)
  have h29 : ¬ p true 2 6 := fun t => c343 h _x26 h2 t h3 _x29 h26
  have h30 : ¬ p false 2 5 := fun t => c690 h h10 h27 h19 t h1 h9
  have h31 : ¬ p true 0 1 := fun t => c517 h _x26 t h13 h28 h3 h4
  have h32 : p true 2 5 := Classical.byContradiction (fun t => c14 h h30 t)
  have h33 : p true 0 3 := Classical.byContradiction (fun t => c955 h h31 t h14 _x27 h5 h15 _x34 h29)
  exact c105 h h33 h2 h32 h7 h13 _x29
theorem c10104 (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10103 h t _x34 _x2 _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c619 h h2 _x26 h0 t _x29 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c10102 h h4 t _x34 _x2 _x26 _x29
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h5 _x29)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h9 : ¬ p true 1 2 := fun t => c313 h _x26 h7 t _x29 h1 h8
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h14 : ¬ p true 0 4 := fun t => c513 h t h13 _x29 h1 h8 h0
  have h15 : ¬ p true 2 5 := fun t => c285 h h7 h13 _x29 h1 h8 t
  have h16 : ¬ p true 3 4 := fun t => c503 h h2 h13 _x29 t h0 h8
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h16)
  have h20 : ¬ p false 0 3 := fun t => c128 h h17 t h6 h18 h10 h4
  have h21 : ¬ p false 3 6 := fun t => c768 h h4 h10 h18 h6 t h12
  have h22 : ¬ p false 1 6 := fun t => c766 h t h10 h18 h6 h19 h12
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p true 2 3 := fun t => c325 h _x26 h7 t _x29 h23 h8
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h24)
  have h26 : p true 2 6 := Classical.byContradiction (fun t => c1490 h h9 h24 h15 t h14 h3 h16 h11)
  have h27 : ¬ p false 1 5 := fun t => c9002 h h19 _x1 h20 h22 h21 h25 h10 h17 h6 t h12
  have h28 : ¬ p true 1 5 := fun t => c343 h _x26 h7 h26 h1 _x29 t
  exact c10 h h27 h28
theorem c10105 (_x33 : p true 2 3) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 0 6 := Classical.byContradiction (fun t => c10103 h t _x34 _x2 _x26 _x29)
  have h3 : ¬ p true 1 4 := fun t => c619 h h2 _x26 h0 t _x29 h1
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h3)
  have h5 : ¬ p false 0 6 := fun t => c10102 h h4 t _x34 _x2 _x26 _x29
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h5 _x29)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h9 : ¬ p true 1 2 := fun t => c313 h _x26 h7 t _x29 h1 h8
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p true 0 4 := fun t => c633 h t h7 _x33 h1 h8 h0
  have h14 : ¬ p true 1 6 := fun t => c325 h _x26 h7 _x33 _x29 t h8
  have h15 : ¬ p true 3 4 := fun t => c623 h h2 h7 _x33 t h0 h8
  have h16 : ¬ p true 1 5 := fun t => c323 h h2 h7 _x33 _x29 t h8
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h15)
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c1300 h t h9 h16 h14 h13 _x34 h15 h11)
  have h20 : ¬ p false 2 5 := fun t => c766 h h17 h10 t h6 h18 h12
  have h21 : ¬ p true 2 5 := fun t => c285 h h7 h19 _x29 h1 h8 t
  exact c14 h h20 h21
theorem c10106 (_x35 : p true 2 5) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p true 2 3 := fun t => c10105 h t _x34 _x2 _x26 _x29
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t h0
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c10103 h t _x34 _x2 _x26 _x29)
  have h7 : ¬ p true 1 4 := fun t => c619 h h6 _x26 h4 t _x29 h5
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h7)
  have h9 : ¬ p false 0 6 := fun t => c10102 h h8 t _x34 _x2 _x26 _x29
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h9 _x29)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h13 : ¬ p true 1 2 := fun t => c313 h _x26 h0 t _x29 h5 h12
  have h14 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  have h16 : ¬ p true 3 4 := fun t => c651 h h6 h0 _x35 h4 t h5
  have h17 : ¬ p true 1 5 := fun t => c331 h h6 h0 _x35 t _x29 h5
  have h18 : ¬ p true 0 1 := fun t => c285 h h0 t _x29 h5 h12 _x35
  have h19 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c1261 h h18 h13 h7 h17 t h1 h16 h3)
  have h21 : ¬ p false 1 6 := fun t => c854 h t h19 h10 h2 h11 h15
  have h22 : ¬ p true 1 6 := fun t => c337 h h20 h0 _x35 h12 t _x29
  exact c11 h h21 h22
theorem c10107 (_x16 : p false 3 4) (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c10103 h t _x34 _x2 _x26 _x29)
  have h4 : ¬ p true 1 4 := fun t => c619 h h3 _x26 h1 t _x29 h2
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c10102 h h5 t _x34 _x2 _x26 _x29
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h6 _x29)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c10104 h t _x34 _x2 _x26 _x29)
  have h9 : ¬ p true 2 5 := fun t => c10106 h t _x34 _x2 _x26 _x29
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c48 h t h8 h5 h0 h10 h7
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h14 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h15 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 0 4 := fun t => c30 h t h8 h14 h10 h7 _x16
  have h18 : ¬ p false 1 6 := fun t => c766 h t h14 h10 h7 _x16 h16
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  exact c561 h h19 h12 _x29 h20 h13 h1
theorem c10108 (_x34 : ¬ p true 2 4) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h5 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c10103 h t _x34 _x2 _x26 _x29)
  have h8 : ¬ p true 1 4 := fun t => c619 h h7 _x26 h4 t _x29 h3
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c10102 h h9 t _x34 _x2 _x26 _x29
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h10 _x29)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c10104 h t _x34 _x2 _x26 _x29)
  have h13 : ¬ p true 2 3 := fun t => c10105 h t _x34 _x2 _x26 _x29
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h15 : ¬ p true 2 5 := fun t => c10106 h t _x34 _x2 _x26 _x29
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h17 : ¬ p false 0 3 := fun t => c48 h t h12 h9 h6 h16 h11
  have h18 : p true 0 3 := Classical.byContradiction (fun t => c3 h h17 t)
  have h19 : ¬ p false 3 4 := fun t => c10107 h t _x34 _x2 _x26 _x29
  have h20 : p true 3 4 := Classical.byContradiction (fun t => c16 h h19 t)
  have h21 : ¬ p true 2 6 := fun t => c659 h _x26 h2 t h3 h20 h4
  have h22 : ¬ p true 0 1 := fun t => c503 h h7 t _x29 h20 h4 h0
  have h23 : ¬ p true 1 6 := fun t => c621 h h7 _x26 h4 h20 _x29 t
  have h24 : p true 1 5 := Classical.byContradiction (fun t => c1192 h h22 h8 t h23 h13 _x34 h15 h21)
  have h25 : ¬ p true 0 4 := fun t => c595 h h7 t h20 _x29 h24 h0
  exact c5496 h h25 h24 _x34 h15 h5 h4 h12 h18 h1 h14 _x29 h2
theorem c10109 (_x22 : p true 0 1) (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10108 h t _x2 _x26 _x29)
  have h4 : ¬ p true 3 4 := fun t => c637 h _x26 h2 h3 t h1 h0
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 h1 h0 h7
  have h9 : ¬ p true 1 6 := fun t => c429 h h2 _x22 t h0 h7 h3
  have h10 : ¬ p true 2 3 := fun t => c35 h _x26 _x22 _x29 t h3 h7
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  exact c260 h _x6 h11 h5 h13 h6 h12
theorem c10110 (_x6 : p false 0 6) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10108 h t _x2 _x26 _x29)
  have h4 : ¬ p true 3 4 := fun t => c637 h _x26 h2 h3 t h1 h0
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 0 3 := fun t => c641 h t h2 h3 h6 h0 h1
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h10 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h10)
  have h12 : ¬ p true 0 1 := fun t => c10109 h t _x6 _x2 _x26 _x29
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c152 h h8 h13 h9 t h11 h5
  have h15 : ¬ p false 2 3 := fun t => c142 h _x6 h13 h9 t h5 h11
  have h16 : p true 2 6 := Classical.byContradiction (fun t => c15 h h14 t)
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c12 h h15 t)
  have h18 : ¬ p true 1 5 := fun t => c819 h t _x29 h1 h16 h3 h6
  have h19 : ¬ p true 1 6 := fun t => c791 h t _x29 h17 h3 h6 h0
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h22 : ¬ p false 3 5 := fun t => c526 h _x6 h13 h20 t h5 h11
  have h23 : ¬ p false 5 6 := fun t => c536 h h8 h13 h20 t h11 h5
  have h24 : ¬ p false 4 5 := fun t => c566 h _x6 h8 h5 t h20 h21
  have h25 : ¬ p false 0 5 := fun t => c568 h t h8 h5 h11 h21 h20
  have h26 : ¬ p false 2 4 := fun t => c244 h _x6 h8 h5 t h9 h21
  exact c1518 h _x2 h15 h26 h14 h25 h22 h24 h23
theorem c10111 (_x22 : p true 0 1) (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : ¬ p false 0 6 := fun t => c10110 h t _x2 _x26 _x29
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 1 4 := fun t => c619 h h3 _x26 h0 t _x29 h1
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 _x29)
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10108 h t _x2 _x26 _x29)
  have h10 : ¬ p true 0 3 := fun t => c641 h t h8 h9 h0 h7 h1
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c10040 h t _x2 _x26 _x29)
  have h13 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 h1 h7 h0
  have h14 : ¬ p true 2 5 := fun t => c285 h h8 _x22 _x29 h1 h7 t
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  exact c128 h h15 h11 h6 h16 h12 h5
theorem c10112 (_x2 : ¬ p false 0 2) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c10081 h t _x2 _x26 _x29)
  have h4 : ¬ p true 1 2 := fun t => c313 h _x26 h2 t _x29 h0 h3
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10108 h t _x2 _x26 _x29)
  have h6 : ¬ p true 0 3 := fun t => c641 h t h2 h5 h1 h3 h0
  have h7 : ¬ p true 3 4 := fun t => c637 h _x26 h2 h5 t h0 h3
  have h8 : ¬ p false 0 6 := fun t => c10110 h t _x2 _x26 _x29
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 1 4 := fun t => c619 h h9 _x26 h1 t _x29 h0
  have h11 : ¬ p true 3 5 := fun t => c639 h h9 h2 h5 h1 t h0
  have h12 : ¬ p true 2 3 := fun t => c739 h h9 _x26 h1 h5 t h0
  have h13 : ¬ p true 0 1 := fun t => c10111 h t _x2 _x26 _x29
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c1261 h h13 h4 h10 t h6 h12 h7 h11)
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c1256 h h13 h4 h10 t h6 h12 h7 h11)
  exact c447 h h9 h2 h5 h1 h14 h15
theorem c10113 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : ¬ p true 3 4 := fun t => c71 h _x26 _x23 _x28 _x29 t h2
  have h6 : ¬ p true 2 5 := fun t => c10027 h _x22 t _x28 _x23 _x26 _x29
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h5)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : ¬ p false 3 5 := fun t => c646 h h0 h1 h8 t h7 h4
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c10033 h _x34 t _x27 h6 h8 _x28 _x23 _x26 _x29)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  exact c7804 h _x23 h2 _x26 _x29 h10 h11
theorem c10114 (_x12 : ¬ p false 2 3) (_x35 : p true 2 5) (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 3 5 := fun t => c634 h h2 h1 h4 _x16 t h3
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h h5 t)
  have h7 : ¬ p true 2 6 := fun t => c271 h _x26 _x22 _x28 t h0 h6
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t h5)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : ¬ p true 3 4 := fun t => c23 h _x26 _x22 _x28 h11 t h10
  have h13 : ¬ p true 0 4 := fun t => c25 h t _x22 _x28 h11 h6 h10
  have h14 : ¬ p true 1 6 := fun t => c303 h _x26 _x22 t h0 h11 _x35
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c1860 h h13 t _x34 h12 _x27 h14 h7 _x42)
  have h17 : ¬ p false 0 3 := fun t => c220 h t h1 h8 h15 h9 _x16
  have h18 : ¬ p false 0 5 := fun t => c444 h t h1 h4 h9 h15 h3
  exact c7793 h h15 _x12 _x35 h18 h17 _x34 _x28 h4 _x29 h16 h5
theorem c10115 (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : ¬ p false 3 5 := fun t => c634 h h2 h1 h4 _x16 t h3
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t h5)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c10114 h t h10 _x16 _x42 h7 h0 _x27 _x34 _x26 _x29)
  have h12 : ¬ p false 4 5 := fun t => c622 h h2 h1 h11 _x16 t h3
  have h13 : ¬ p false 0 5 := fun t => c624 h t h1 h11 _x16 h9 h3
  have h14 : ¬ p false 1 3 := fun t => c202 h h2 h1 h11 t h6 h9
  have h15 : ¬ p false 1 6 := fun t => c206 h h2 h1 h11 _x16 h6 t
  exact c1331 h _x1 _x7 h14 h15 h13 _x14 h5 h12
theorem c10116 (_x4 : p false 0 4) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x10 : ¬ p false 1 5) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x6 : p false 0 6) (_x2 : p false 0 2) : False := by
  have h0 : ¬ p false 3 6 := fun t => c654 h _x4 _x2 _x14 _x21 t _x16
  have h1 : ¬ p false 1 6 := fun t => c456 h _x4 _x2 _x14 _x21 t _x9
  exact c8352 h _x21 _x10 _x1 _x9 _x17 _x3 h0 _x16 h1 _x6 _x14 _x4
theorem c10117 (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 2 := fun t => c10113 h t h2 h1 _x27 _x34 _x26 _x29
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : ¬ p false 3 5 := fun t => c634 h h4 h6 h5 _x16 t h0
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h11 t)
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 _x29 t h11)
  have h14 : ¬ p false 1 5 := fun t => c442 h h4 h6 h5 h13 t h0
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c10115 h t _x16 _x42 _x1 _x7 _x27 _x34 _x26 _x29)
  have h16 : ¬ p false 0 3 := fun t => c656 h t h6 h15 h0 h10 _x16
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p false 0 4 := fun t => c10116 h t h16 h15 h14 h13 h11 _x16 h0 _x1 h4 h6
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 1 6 := fun t => c541 h h19 h2 t h7 h12 h8
  have h21 : ¬ p true 2 3 := fun t => c25 h h19 h2 h1 t h12 h8
  have h22 : ¬ p true 2 5 := fun t => c109 h h19 h17 _x29 h1 t h8
  exact c1594 h h3 h21 _x34 h22 _x27 h20 h9 _x42
theorem c10118 (_x42 : ¬ p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 0 2 := fun t => c10113 h t h1 h0 _x27 _x34 _x26 _x29
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h11 : ¬ p false 3 4 := fun t => c10117 h t _x42 _x1 _x7 _x27 _x34 _x26 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 2 3 := fun t => c23 h _x26 h1 h0 t h12 h7
  have h14 : ¬ p true 1 6 := fun t => c539 h _x26 h1 t h6 h12 h7
  have h15 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c1594 h h2 h13 _x34 t _x27 h14 h8 _x42)
  have h18 : ¬ p true 0 3 := fun t => c33 h t h1 h0 h17 h7 h12
  have h19 : ¬ p true 0 4 := fun t => c139 h _x26 t h12 _x29 h0 h17
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : ¬ p false 3 5 := fun t => c644 h h20 h5 h4 h9 h10 t
  have h23 : ¬ p false 0 5 := fun t => c672 h t h20 h15 h4 h9 h10
  have h24 : ¬ p false 2 5 := fun t => c676 h h21 h20 h15 t h10 h9
  exact c7797 h h15 _x7 h16 h23 h24 h21 h9 h10 h20 h4 h3 h22
theorem c10119 (_x17 : ¬ p false 3 5) (_x3 : p false 0 3) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x12 : p false 2 3) (_x4 : p false 0 4) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h3 : ¬ p true 2 6 := fun t => c283 h _x26 h0 _x29 h1 t h2
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h3)
  have h5 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h5 _x29 t _x17)
  have h10 : ¬ p false 1 3 := fun t => c202 h _x6 h6 _x12 t h9 h8
  have h11 : ¬ p false 1 6 := fun t => c206 h _x6 h6 _x12 _x16 h9 t
  have h12 : ¬ p false 4 5 := fun t => c6424 h t _x7 _x1 h10 h8 _x14 h11 _x16 h4 _x3 _x12 h6 _x17
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5120 h h11 h4 _x1 _x17 _x14 _x6 t h12 _x4 _x7 _x12)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c1327 h _x1 _x7 h10 h11 _x14 _x17 h12 t)
  exact c684 h h13 _x3 _x16 _x13 h4 h14
theorem c10120 (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : ¬ p true 2 3 := fun t => c265 h _x26 h1 h0 t h2 _x42
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 0 4 := fun t => c513 h t h1 _x29 h2 _x42 h5
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h12 : ¬ p true 0 3 := fun t => c269 h t h1 h0 h11 _x42 h2
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c10119 h t h13 _x14 _x16 h4 h7 _x1 _x7 _x6 _x13 _x26 _x29)
  have h15 : ¬ p false 5 6 := fun t => c634 h _x6 h8 _x13 _x16 h14 t
  have h16 : ¬ p false 4 5 := fun t => c626 h _x6 h8 h4 h14 t h10
  have h17 : ¬ p false 0 5 := fun t => c734 h _x6 t h14 h4 _x13 h10
  have h18 : p false 1 4 := Classical.byContradiction (fun t => c9934 h _x13 h17 h16 _x16 _x6 _x7 h4 _x14 h8 t h13 _x1 h14 h10)
  have h19 : ¬ p false 1 3 := fun t => c202 h _x6 h8 h4 t h18 h10
  have h20 : ¬ p false 1 6 := fun t => c206 h _x6 h8 h4 _x16 h18 t
  exact c1329 h _x1 _x7 h19 h20 h17 _x14 h16 h15
theorem c10121 (_x16 : p false 3 4) (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h3 : ¬ p true 2 3 := fun t => c265 h _x26 h1 h0 t h2 _x42
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 0 4 := fun t => c513 h t h1 _x29 h2 _x42 h5
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c10120 h t _x16 _x42 _x1 _x7 _x6 _x13 _x26 _x29)
  have h12 : ¬ p false 3 5 := fun t => c646 h _x6 h8 h11 t _x16 h10
  have h13 : ¬ p false 5 6 := fun t => c714 h _x6 h7 _x16 h4 h11 t
  have h14 : ¬ p false 0 5 := fun t => c730 h _x6 t h11 h4 _x16 h10
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t h12)
  have h17 : ¬ p true 2 6 := fun t => c271 h _x26 h1 h0 t h2 h15
  have h18 : ¬ p false 1 3 := fun t => c202 h _x6 h8 h4 t h16 h10
  have h19 : ¬ p false 1 6 := fun t => c206 h _x6 h8 h4 _x16 h16 t
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c1328 h _x1 _x7 h18 h19 h14 h12 t h13)
  have h23 : ¬ p true 3 4 := fun t => c539 h _x26 h1 h21 h2 t h5
  have h24 : ¬ p false 0 3 := fun t => c6891 h _x6 h22 h12 t h14 h7 h8 h10 h20 _x1 _x16
  have h25 : ¬ p true 2 5 := fun t => c9379 h h2 h0 _x6 h21 t h11 h1 h22 h10 _x26
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h27 : p true 1 4 := Classical.byContradiction (fun t => c1495 h _x23 h3 h25 h17 h6 t h23 h9)
  exact c521 h h26 h1 h27 h5 _x42 h2
theorem c10122 (_x1 : ¬ p false 0 1) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 0 2 := fun t => c10113 h t h6 h0 _x27 _x34 _x26 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c10118 h t _x1 _x7 _x27 _x34 _x26 _x29)
  have h9 : ¬ p true 0 4 := fun t => c513 h t h6 _x29 h4 h8 h5
  have h10 : ¬ p true 2 3 := fun t => c265 h _x26 h6 h0 t h4 h8
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : ¬ p false 3 4 := fun t => c10121 h t h8 h7 _x1 _x7 h1 h2 _x26 _x29
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 1 4 := fun t => c517 h _x26 h6 t h14 h4 h8
  have h16 : ¬ p true 1 6 := fun t => c539 h _x26 h6 t h4 h14 h5
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h15)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : ¬ p false 2 5 := fun t => c2042 h h1 h12 h2 h3 h18 h17 h11 t
  have h20 : ¬ p false 0 3 := fun t => c238 h h1 t h12 h2 h17 h18
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : p true 0 3 := Classical.byContradiction (fun t => c3 h h20 t)
  exact c269 h h22 h6 h0 h21 h8 h4
theorem c10123 (_x16 : p false 3 4) (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c10122 h t _x7 _x27 _x34 _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c634 h h3 h5 h4 _x16 t h0
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h2 _x29 t h9)
  have h12 : ¬ p true 2 6 := fun t => c271 h _x26 _x22 h2 t h6 h10
  have h13 : ¬ p false 2 5 := fun t => c404 h h5 h1 h11 h8 h0 t
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h16 : ¬ p false 2 3 := fun t => c170 h h3 h1 h11 _x16 t h14
  exact c10114 h h16 h15 _x16 _x42 _x22 h2 _x27 _x34 _x26 _x29
theorem c10124 (_x42 : ¬ p true 5 6) (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : ¬ p true 0 2 := fun t => c10113 h t _x22 h0 _x27 _x34 _x26 _x29
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10122 h t _x7 _x27 _x34 _x26 _x29)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h6 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c10123 h t _x42 _x22 _x7 _x27 _x34 _x26 _x29
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c23 h _x26 _x22 h0 t h9 h5
  have h11 : ¬ p true 1 6 := fun t => c539 h _x26 _x22 t h4 h9 h5
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c1594 h h1 h10 _x34 t _x27 h11 h6 _x42)
  have h15 : ¬ p false 0 3 := fun t => c186 h t h2 h13 h7 h3 h12
  have h16 : ¬ p true 0 3 := fun t => c33 h t _x22 h0 h14 h5 h9
  exact c3 h h15 h16
theorem c10125 (_x22 : p true 0 1) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10122 h t _x7 _x27 _x34 _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c10124 h t _x22 _x7 _x27 _x34 _x26 _x29)
  have h10 : ¬ p true 0 4 := fun t => c513 h t _x22 _x29 h5 h9 h6
  have h11 : ¬ p true 2 3 := fun t => c265 h _x26 _x22 h1 t h5 h9
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p false 0 3 := fun t => c4881 h h12 t h0 h4
  have h15 : ¬ p false 1 3 := fun t => c154 h h2 h0 t h13 h3 h8
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h17 : ¬ p true 2 6 := fun t => c349 h _x26 h16 _x29 h1 t h9
  have h18 : ¬ p true 1 4 := fun t => c521 h h16 _x22 t h6 h9 h5
  have h19 : ¬ p true 2 5 := fun t => c269 h h16 _x22 h1 t h9 h5
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h17)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h18)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h23 : ¬ p false 3 6 := fun t => c176 h h4 h0 h21 h8 t h13
  have h24 : ¬ p false 3 4 := fun t => c170 h h2 h0 h21 t h13 h20
  have h25 : ¬ p false 5 6 := fun t => c394 h h2 h0 h21 h3 h22 t
  have h26 : ¬ p false 1 5 := fun t => c406 h h2 h0 t h22 h3 h8
  have h27 : ¬ p false 0 5 := fun t => c402 h t h0 h21 h8 h20 h22
  have h28 : ¬ p false 4 5 := fun t => c398 h h2 h0 h21 t h22 h20
  exact c1674 h h14 h15 h24 h23 h27 h26 h28 h25
theorem c10126 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h1 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h3 : ¬ p false 3 5 := fun t => c634 h _x6 h0 _x13 _x16 t _x21
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t h3)
  have h5 : ¬ p false 2 5 := fun t => c404 h h0 _x1 h4 h2 _x21 t
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p false 1 5 := fun t => c416 h h0 _x1 t _x21 h2 _x13
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h10 : ¬ p false 3 6 := fun t => c9740 h h5 _x1 h4 _x28 _x3 h0 _x6 t _x26 _x29
  have h11 : ¬ p true 1 6 := fun t => c367 h _x26 h9 h8 t _x28 h6
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 4 5 := fun t => c428 h h0 _x1 h12 _x21 t _x13
  have h14 : ¬ p false 1 3 := fun t => c214 h _x6 h0 _x13 _x16 t h12
  have h15 : ¬ p false 0 5 := fun t => c444 h t h0 _x13 h4 h12 _x21
  exact c1681 h _x3 h14 _x12 h10 h15 h7 h5 h13
theorem c10127 (_x12 : ¬ p false 2 3) (_x16 : p false 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10122 h t _x7 _x27 _x34 _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : ¬ p false 3 5 := fun t => c634 h h5 h1 h6 _x16 t _x21
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h4 _x29 t h7)
  have h9 : ¬ p false 2 5 := fun t => c404 h h1 h0 h8 h3 _x21 t
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h11 : ¬ p false 1 5 := fun t => c416 h h1 h0 t _x21 h3 h6
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c10125 h t _x7 _x27 _x34 _x26 _x29
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c10126 h t _x12 _x16 _x21 h0 h4 h5 h6 _x26 _x29)
  have h17 : ¬ p false 0 4 := fun t => c4880 h h9 t h16 h1 h0
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c4 h h17 t)
  have h19 : ¬ p true 0 2 := fun t => c85 h h18 t h15 _x29 h12 h14
  have h20 : ¬ p true 0 3 := fun t => c117 h h18 t h15 h4 h12 h14
  have h21 : ¬ p true 1 4 := fun t => c133 h _x26 h18 t _x29 h15 h10
  have h22 : ¬ p true 3 4 := fun t => c139 h _x26 h18 t _x29 h4 h10
  exact c1055 h h13 h19 h20 _x27 h21 _x34 h22 h2
theorem c10128 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c10122 h t _x7 _x27 _x34 _x26 _x29)
  have h1 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : ¬ p false 3 5 := fun t => c634 h h2 h4 h3 _x16 t _x21
  have h10 : p true 3 5 := Classical.byContradiction (fun t => c17 h h9 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h1 _x29 t h9)
  have h12 : ¬ p false 2 5 := fun t => c404 h h4 h0 h11 h8 _x21 t
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c10127 h t _x16 _x21 _x7 _x27 _x34 _x26 _x29)
  have h15 : ¬ p true 0 2 := fun t => c5792 h h14 _x29 h10 t
  have h16 : ¬ p false 1 6 := fun t => c188 h h4 h0 t h8 _x16 h14
  have h17 : ¬ p false 2 6 := fun t => c170 h h2 h0 h11 _x16 h14 t
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h20 : ¬ p true 3 4 := fun t => c771 h h18 h1 h13 h6 t h5
  have h21 : ¬ p true 0 3 := fun t => c367 h _x26 t h5 h18 h1 h13
  exact c4801 h h10 h7 h21 h19 h15 _x34 h5 h1 h6 _x29 h20 _x26
theorem c10129 (_x14 : ¬ p false 2 5) (_x16 : ¬ p false 3 4) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x13 : p false 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h5 : ¬ p false 1 5 := fun t => c416 h h1 _x1 t h4 h3 _x13
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h h5 t)
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h8 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h9 : ¬ p true 2 6 := fun t => c779 h h6 _x28 t h7 h8 h0
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : ¬ p true 0 2 := fun t => c71 h _x26 t _x28 _x29 h8 h0
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h13 : ¬ p true 1 6 := fun t => c771 h t _x28 h12 h0 h8 h7
  have h14 : ¬ p true 0 4 := fun t => c139 h _x26 t h8 _x29 _x28 h12
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c1159 h _x22 h11 t h14 h13 h9 h2 _x42)
  have h18 : ¬ p false 4 5 := fun t => c428 h h1 _x1 h15 h4 t _x13
  have h19 : ¬ p false 0 3 := fun t => c4881 h h16 t _x1 h1
  have h20 : ¬ p true 1 4 := fun t => c123 h _x26 h17 h8 t _x28 h12
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h20)
  have h22 : ¬ p false 0 5 := fun t => c396 h t _x1 h21 _x13 h10 h4
  have h23 : ¬ p false 3 6 := fun t => c9739 h h10 h16 _x14 _x1 _x13 h21 _x28 h19 h1 _x6 t h3 _x26
  have h24 : p false 1 3 := Classical.byContradiction (fun t => c1676 h h19 t _x16 h23 h22 h5 _x14 h18)
  have h25 : p false 2 3 := Classical.byContradiction (fun t => c1671 h h19 t _x16 h23 h22 h5 _x14 h18)
  exact c4666 h h3 h25 _x13 _x14 h24 h16 h1 _x1
theorem c10130 (_x42 : ¬ p true 5 6) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 1 := fun t => c10125 h t _x7 _x27 _x34 _x26 _x29
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c10122 h t _x7 _x27 _x34 _x26 _x29)
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h7 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h10 : ¬ p false 1 5 := fun t => c416 h h5 h1 t h9 h8 h4
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c10128 h t h9 _x7 _x27 _x34 _x26 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 0 2 := fun t => c71 h _x26 t h2 _x29 h13 h6
  have h15 : p false 2 5 := Classical.byContradiction (fun t => c10129 h t h12 _x42 h0 h1 h2 h3 h4 _x26 _x29)
  have h16 : ¬ p false 1 4 := fun t => c394 h h3 h1 t h4 h15 h9
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h16 t)
  have h18 : p false 3 5 := Classical.byContradiction (fun t => c7932 h h2 _x29 h16 t)
  have h19 : ¬ p false 0 3 := fun t => c644 h t h5 h4 h8 h9 h18
  have h20 : p true 0 3 := Classical.byContradiction (fun t => c3 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c123 h _x26 h20 h13 h17 h2 t
  have h22 : ¬ p true 2 3 := fun t => c115 h _x26 h20 t h2 h17 h6
  exact c7758 h h22 _x27 h17 h6 h11 h13 h14 _x42 h21 _x26 h20 _x34
theorem c10131 (_x12 : ¬ p false 2 3) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h1 : ¬ p false 5 6 := fun t => c10128 h _x16 t _x7 _x27 _x34 _x26 _x29
  have h2 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c10130 h t _x7 _x27 _x34 _x26 _x29)
  have h5 : ¬ p true 0 2 := fun t => c313 h _x26 t h2 _x29 h3 h4
  have h6 : ¬ p true 0 1 := fun t => c10125 h t _x7 _x27 _x34 _x26 _x29
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c10122 h t _x7 _x27 _x34 _x26 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h11 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h14 : ¬ p true 1 4 := fun t => c753 h t h2 h13 h3 h4 h10
  have h15 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h14)
  have h16 : ¬ p true 0 4 := fun t => c9807 h h0 _x27 h6 h14 _x34 h5 h2 t _x26 _x29
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h18 : ¬ p false 0 3 := fun t => c4881 h h17 t h7 h9
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p false 3 6 := fun t => c9740 h _x14 h7 h15 h2 h18 h9 h8 t _x26 _x29
  have h21 : ¬ p true 2 6 := fun t => c349 h _x26 h19 _x29 h2 t h4
  have h22 : ¬ p true 1 6 := fun t => c367 h _x26 h19 h3 t h2 h0
  have h23 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h21)
  have h24 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h25 : ¬ p false 1 3 := fun t => c160 h h9 h7 t _x16 h12 h23
  have h26 : ¬ p false 4 5 := fun t => c6337 h h24 _x16 h23 h7 h18 h15 t _x14 _x12 h9
  have h27 : p false 0 5 := Classical.byContradiction (fun t => c6357 h _x16 h1 t h26 h15 h7 h23 h12 h18 _x14 _x12 h9)
  have h28 : p false 1 5 := Classical.byContradiction (fun t => c8209 h t h25 h1 _x12 h24 h15 h18 h26 h23 h20 h17)
  exact c462 h h27 h9 h23 h12 h15 h28
theorem c10132 (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c10130 h t _x7 _x27 _x34 _x26 _x29)
  have h3 : ¬ p true 0 2 := fun t => c313 h _x26 t h0 _x29 h1 h2
  have h4 : ¬ p true 0 1 := fun t => c10125 h t _x7 _x27 _x34 _x26 _x29
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c10122 h t _x7 _x27 _x34 _x26 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c10131 h t _x14 _x16 _x7 _x27 _x34 _x26 _x29)
  have h12 : ¬ p false 1 6 := fun t => c188 h h6 h5 t h9 _x16 h11
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p true 3 4 := fun t => c771 h h13 h0 h10 h7 t h1
  have h15 : ¬ p true 0 3 := fun t => c367 h _x26 t h1 h13 h0 h10
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c1055 h h4 h3 h15 _x27 t _x34 h14 h8)
  have h18 : ¬ p false 0 4 := fun t => c4880 h _x14 t h16 h6 h5
  have h19 : ¬ p true 0 4 := fun t => c589 h _x26 t h17 _x29 h1 h2
  exact c4 h h18 h19
theorem c10134 (_x3 : ¬ p false 0 3) (_x12 : ¬ p false 2 3) (_x10 : ¬ p false 1 5) (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x16 : p false 3 4) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x6 : p false 0 6) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h2 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h2)
  have h4 : ¬ p false 3 5 := fun t => c646 h _x6 h1 _x14 t _x16 h3
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t h4)
  have h6 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h9 : ¬ p true 2 6 := fun t => c349 h _x26 h8 _x29 _x28 t _x42
  have h10 : ¬ p true 1 6 := fun t => c357 h _x26 h8 h0 _x28 t _x42
  have h11 : ¬ p true 0 4 := fun t => c117 h t h8 h0 _x28 h6 h7
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h14 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h15 : ¬ p false 1 3 := fun t => c160 h h1 _x1 t _x16 h3 h12
  have h16 : ¬ p false 3 6 := fun t => c172 h h1 _x1 h5 _x16 t h12
  have h17 : ¬ p false 4 5 := fun t => c398 h _x6 _x1 h5 t _x14 h12
  exact c8209 h _x10 h15 _x21 _x12 h13 h5 _x3 h17 h12 h16 h14
theorem c10135 (_x12 : ¬ p false 2 3) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c10122 h t _x7 _x27 _x34 _x26 _x29)
  have h3 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h3)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c10132 h t _x16 _x7 _x27 _x34 _x26 _x29)
  have h6 : ¬ p false 1 5 := fun t => c406 h h1 h2 t h5 h0 h4
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p false 5 6 := fun t => c10128 h _x16 t _x7 _x27 _x34 _x26 _x29
  have h9 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c10130 h t _x7 _x27 _x34 _x26 _x29)
  have h12 : ¬ p true 0 2 := fun t => c313 h _x26 t h9 _x29 h10 h11
  have h13 : ¬ p true 0 1 := fun t => c10125 h t _x7 _x27 _x34 _x26 _x29
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h17 : ¬ p true 1 4 := fun t => c753 h t h9 h16 h10 h11 h15
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c10134 h t _x12 h6 h5 h8 _x16 h11 h2 h9 h1 _x26 _x29)
  have h19 : ¬ p false 0 4 := fun t => c4881 h t h18 h2 h14
  have h20 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h21 : ¬ p true 0 3 := fun t => c117 h h20 t h16 h9 h7 h15
  have h22 : ¬ p true 3 4 := fun t => c141 h _x26 h20 t h16 h9 h7
  exact c1055 h h13 h12 h21 _x27 h17 _x34 h22 h3
theorem c10136 (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x27 : ¬ p true 0 6) (_x34 : ¬ p true 2 4) (_x26 : p true 0 5) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 2 := Classical.byContradiction (fun t => c7 h _x7 t)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10020 h t _x26 _x29)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c10130 h t _x7 _x27 _x34 _x26 _x29)
  have h3 : ¬ p true 0 2 := fun t => c313 h _x26 t h0 _x29 h1 h2
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c10122 h t _x7 _x27 _x34 _x26 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c10112 h t _x26 _x29)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c9674 h t _x26 _x29)
  have h9 : ¬ p true 4 6 := fun t => c8848 h t _x26 _x29
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c10132 h t _x16 _x7 _x27 _x34 _x26 _x29)
  have h12 : ¬ p false 1 5 := fun t => c406 h h5 h4 t h11 h6 h10
  have h13 : ¬ p false 3 5 := fun t => c646 h h5 h7 h11 t _x16 h10
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h15 : p true 3 5 := Classical.byContradiction (fun t => c17 h h13 t)
  have h16 : p false 1 4 := Classical.byContradiction (fun t => c7932 h h0 _x29 t h13)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c10135 h t _x16 _x7 _x27 _x34 _x26 _x29)
  have h18 : ¬ p false 2 6 := fun t => c170 h h5 h4 h16 _x16 h17 t
  have h19 : p true 2 6 := Classical.byContradiction (fun t => c15 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c369 h _x26 t h1 h19 h0 h14
  have h21 : ¬ p true 3 4 := fun t => c789 h _x29 h0 h19 h2 h8 t
  exact c4801 h h15 h9 h20 h19 h3 _x34 h1 h0 h8 _x29 h21 _x26
theorem c10137 (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x18 : ¬ p false 3 6) (_x3 : ¬ p false 0 3) (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x15 : p false 2 6) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x2 : p false 0 2) (_x20 : p false 4 6) : False := by
  have h0 : ¬ p false 1 5 := fun t => c416 h _x2 _x1 t _x21 _x20 _x13
  have h1 : ¬ p false 4 5 := fun t => c400 h _x2 _x1 _x9 t _x21 _x15
  have h2 : ¬ p false 0 5 := fun t => c396 h t _x1 _x9 _x13 _x15 _x21
  exact c1671 h _x3 _x12 _x16 _x18 h2 h0 _x14 h1
end A5.SevenCert
