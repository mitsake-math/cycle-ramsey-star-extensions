import A5Seven049
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c10947 (_x39 : ¬ p true 3 6) (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h8 : ¬ p false 1 5 := fun t => c492 h h6 h5 t h7 _x13 _x15
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 0 4 := fun t => c63 h t h3 h9 h0 h2 h1
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h14 : ¬ p true 0 3 := fun t => c10946 h t _x39 _x7 _x17 _x15 _x1 _x12 _x28 _x13 _x27 _x29
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : ¬ p false 4 5 := fun t => c698 h h5 h15 h13 _x15 _x13 t
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c815 h t _x29 h0 h17 h1 h12
  have h19 : ¬ p true 0 2 := fun t => c45 h t h3 _x29 h0 h17 h1
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h19)
  exact c8281 h _x13 h20 h6 h15 h21 _x15 h13 h16 _x28 h11 _x29
theorem c10948 (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h4 : ¬ p false 1 5 := fun t => c492 h h2 h1 t h3 _x13 _x15
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h4 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c10947 h t _x7 _x17 _x15 _x1 _x12 _x28 _x13 _x27 _x29)
  have h12 : ¬ p true 4 6 := fun t => c763 h h5 _x28 h10 t h11 h6
  have h13 : ¬ p true 0 2 := fun t => c293 h t h7 h5 h6 h11 h9
  have h14 : ¬ p true 4 5 := fun t => c819 h h5 _x29 h11 h9 h10 t
  have h15 : ¬ p true 1 4 := fun t => c833 h h5 t h10 h9 h11 h6
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h19 : ¬ p false 1 6 := fun t => c458 h h1 h17 _x15 t h3 h18
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c10404 h _x15 h19 h4 h17 _x1 t h18 h3 _x7 _x12 _x13 h2 h1)
  have h22 : ¬ p true 3 4 := fun t => c857 h h20 h5 h6 t h10 h9
  have h23 : ¬ p false 3 6 := fun t => c658 h h1 h17 _x15 t h21 h18
  have h24 : ¬ p true 2 5 := fun t => c3374 h h8 h22 t h5 h11 h15 h14 h12 h6 _x29 h20 h9
  have h25 : ¬ p false 2 5 := fun t => c10645 h _x15 h16 h3 _x1 _x12 h23 _x17 t _x13 h2 h1
  exact c14 h h25 h24
theorem c10949 (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h8 : ¬ p false 1 5 := fun t => c492 h h3 h5 t h7 _x13 _x15
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c10948 h t _x17 _x15 _x1 _x12 _x28 _x13 _x27 _x29)
  have h11 : ¬ p false 4 5 := fun t => c498 h h3 h5 t h7 h10 _x15
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 h1 t h12 h6
  have h14 : ¬ p true 3 6 := fun t => c819 h h9 _x29 t h1 h2 h12
  have h15 : ¬ p true 0 2 := fun t => c45 h t h0 _x29 h6 h12 h2
  have h16 : ¬ p true 0 3 := fun t => c29 h t h0 _x28 h2 h12 h6
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h18 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h14)
  have h19 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  exact c196 h h20 h19 h10 h7 h17 h18
theorem c10950 (_x39 : ¬ p true 3 6) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 3 4 := fun t => c736 h h2 h1 _x17 t _x13 _x15
  have h4 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h7 : ¬ p false 0 4 := fun t => c712 h h1 t _x13 _x15 h6 _x17
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 4 6 := fun t => c157 h h8 _x22 _x29 _x33 h5 t
  have h10 : ¬ p true 1 6 := fun t => c179 h h8 _x22 t h5 _x33 h4
  have h11 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h9)
  have h12 : ¬ p false 0 2 := fun t => c642 h h1 t _x13 h11 h6 _x17
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c10718 h t h10 _x28 h13 h8 h4 _x39 h9 _x22 _x33 _x27 h0
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10719 h t h14 h10 h13 h4 _x39 h9 _x22 _x27 _x29)
  have h16 : ¬ p true 4 5 := fun t => c85 h h8 h13 _x33 _x29 h15 t
  have h17 : ¬ p true 2 5 := fun t => c59 h h8 _x22 h15 t _x33 h4
  exact c1894 h h0 h17 h14 h16 _x27 h10 _x39 h9
theorem c10951 (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 3 4 := fun t => c736 h h1 h0 _x17 t _x13 _x15
  have h3 : ¬ p false 0 3 := fun t => c694 h h1 t _x17 _x19 _x13 _x15
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c10895 h _x4 t h3 _x7 h2 _x17 _x1 _x12 _x15 _x13 h0)
  exact c10894 h h5 _x19 h4 _x7 _x17 _x1 _x12 _x15 _x28 _x13 _x34 _x27 _x26
theorem c10952 (_x7 : ¬ p false 1 2) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10949 h t _x15 _x1 _x12 _x28 _x13 _x27 _x29)
  have h6 : ¬ p false 3 4 := fun t => c736 h h4 h3 h5 t _x13 _x15
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c10950 h t h5 _x15 h0 h8 _x28 _x13 _x27 _x29)
  have h10 : ¬ p true 0 4 := fun t => c151 h t h0 _x28 h1 h9 h7
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p false 4 5 := fun t => c10951 h t _x7 h11 h5 _x15 _x1 _x12 _x28 _x13 h12 _x27 h2
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c819 h t _x29 h9 h1 h12 h14
  have h16 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h1 t h14 h7
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : ¬ p false 1 4 := fun t => c492 h h4 h3 h17 t _x13 _x15
  exact c10898 h h11 h19 h18 _x7 h6 h5 _x1 _x12 _x15 _x13 h3
theorem c10953 (_x19 : p false 4 5) (_x7 : p false 1 2) (_x4 : p false 0 4) (_x17 : p false 3 5) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c712 h _x5 _x4 _x13 _x15 t _x17
  have h1 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h2 : ¬ p false 0 3 := fun t => c694 h _x6 t _x17 _x19 _x13 _x15
  have h3 : ¬ p false 1 4 := fun t => c498 h _x6 _x5 _x19 t _x7 _x15
  have h4 : ¬ p false 1 5 := fun t => c482 h _x6 _x4 _x19 t _x7 _x15
  have h5 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 _x19 _x13 _x7 t
  exact c1220 h _x1 h3 h4 h5 h2 _x12 h1 h0
theorem c10954 (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c10949 h t _x15 _x1 _x12 _x28 _x13 _x27 _x29)
  have h8 : ¬ p false 3 4 := fun t => c736 h h4 h6 h7 t _x13 _x15
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c10950 h t h7 _x15 h0 h1 _x28 _x13 _x27 _x29)
  have h11 : ¬ p true 0 4 := fun t => c151 h t h0 _x28 h2 h10 h9
  have h12 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h11)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c10952 h t _x15 _x1 _x12 _x28 _x13 _x27 _x29)
  have h14 : ¬ p false 4 5 := fun t => c10953 h t h13 h12 h7 _x15 _x1 _x12 _x13 h4 h6
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c819 h t _x29 h10 h2 h3 h15
  have h17 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h2 t h15 h9
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  exact c474 h h4 h12 _x13 h13 h18 h19
theorem c10955 (_x24 : p true 0 3) (_x25 : ¬ p true 0 4) (_x35 : p true 2 5) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) : False := by
  have h0 : ¬ p true 3 4 := fun t => c61 h _x24 _x22 _x31 _x35 _x34 t
  have h1 : ¬ p true 5 6 := fun t => c273 h _x24 _x22 _x28 _x36 t _x38
  have h2 : ¬ p true 1 6 := fun t => c301 h _x24 _x22 t _x36 _x35 _x38
  have h3 : ¬ p true 1 4 := fun t => c49 h _x24 _x22 t _x34 _x35 _x38
  exact c1849 h _x25 h3 h0 _x40 _x27 h2 _x39 h1
theorem c10956 (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c612 h h8 h10 t h2 _x16 h1
  have h12 : ¬ p false 2 5 := fun t => c732 h h8 h10 t _x13 _x16 h1
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  have h15 : ¬ p true 0 4 := fun t => c63 h t h4 h13 h3 h5 h7
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h15)
  have h17 : ¬ p true 0 3 := fun t => c10955 h t h15 h14 h13 _x40 _x39 h3 h4 h6 _x28 h7 _x27
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 1 6 := fun t => c578 h h10 h18 h1 t h2 h0
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c10338 h h0 h18 _x1 t h2 h1 _x12 h12 _x13 h8 _x29)
  have h21 : ¬ p false 5 6 := fun t => c9785 h _x13 t _x16 _x7 h2 h12 _x1 h18 h20 h8 _x17 h1
  have h22 : ¬ p true 4 6 := fun t => c3124 h h3 h7 h6 h1 h0 t h14 _x29 h10 h18
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h25 : ¬ p true 3 4 := fun t => c857 h h23 h13 h3 t h7 h6
  have h26 : ¬ p true 1 4 := fun t => c7525 h h23 h10 h16 h18 h24 h1 _x28 h7 _x29 t _x17
  exact c3936 h h6 h13 _x28 h24 _x29 h26 h25 h5 h23 _x40 h3 h22
theorem c10957 (_x24 : p true 0 3) (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 5 6 := fun t => c273 h _x24 _x22 _x28 _x36 t h1
  have h3 : ¬ p true 1 6 := fun t => c181 h _x24 _x22 t _x36 _x34 h0
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : ¬ p false 0 2 := fun t => c442 h _x6 t _x13 _x9 _x10 h4
  have h7 : ¬ p false 2 5 := fun t => c496 h _x6 _x5 t _x13 _x9 h5
  have h8 : ¬ p false 0 3 := fun t => c578 h _x5 t _x18 h5 _x9 _x19
  exact c10400 h h8 h6 _x17 _x15 _x16 _x19 _x9 _x7 h7 _x6 _x5
theorem c10958 (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 3 := fun t => c10957 h t _x10 _x16 _x19 _x7 _x18 _x9 _x17 _x15 _x22 _x36 _x28 _x13 _x34 _x6 _x5
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c578 h _x5 h4 _x18 t _x9 _x19
  have h6 : ¬ p false 4 6 := fun t => c582 h _x5 h4 _x18 t _x9 _x10
  have h7 : p true 1 6 := Classical.byContradiction (fun t => c11 h h5 t)
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c1712 h h1 _x12 _x16 _x17 h5 _x15 h6 t)
  have h9 : ¬ p true 0 4 := fun t => c179 h t _x22 h7 _x36 h2 h0
  have h10 : ¬ p false 0 4 := fun t => c584 h t h4 _x18 h8 _x10 _x9
  exact c4 h h10 h9
theorem c10959 (_x40 : ¬ p true 4 5) (_x7 : ¬ p false 1 2) (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : ¬ p false 3 4 := fun t => c10956 h t _x40 _x7 _x39 _x17 _x1 _x12 _x28 _x13 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 1 5 := fun t => c10958 h t h11 h10 _x7 h0 h1 _x17 h3 h4 _x12 h5 _x28 _x13 h6 h7 h9
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c857 h t h14 h2 h12 h6 h5
  have h16 : ¬ p true 5 6 := fun t => c805 h h14 _x29 h12 h6 h5 t
  have h17 : ¬ p true 0 2 := fun t => c65 h t h4 h14 h2 h12 h6
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h20 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h17)
  exact c444 h h9 h20 _x13 h1 h18 h19
theorem c10960 (_x40 : p true 4 5) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 2 := fun t => c45 h t _x22 _x29 h1 _x40 _x34
  have h3 : ¬ p true 1 6 := fun t => c815 h t _x29 h1 _x40 _x34 _x36
  have h4 : ¬ p true 0 3 := fun t => c29 h t _x22 _x28 _x34 _x40 h1
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h7 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  exact c212 h h7 h5 _x13 h0 h6 _x18
theorem c10961 (_x16 : p false 3 4) (_x7 : p false 1 2) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 _x19 _x13 _x7 t
  have h1 : ¬ p false 2 5 := fun t => c732 h _x6 _x5 t _x13 _x16 _x18
  exact c10454 h _x18 h0 _x19 _x1 _x9 _x16 _x7 _x12 h1 _x6 _x5
theorem c10962 (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p true 4 5 := fun t => c10960 h t h9 _x17 h2 h4 _x28 _x13 h5 _x29
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c10959 h h10 t _x39 _x17 _x1 _x12 _x28 _x13 _x27 _x29)
  have h13 : ¬ p false 1 6 := fun t => c500 h h6 h8 h11 _x13 h12 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p false 3 4 := fun t => c10961 h t h12 h11 h9 h0 _x1 _x12 _x13 h6 h8
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 0 4 := fun t => c179 h t h2 h14 h4 h3 h16
  have h18 : ¬ p true 1 5 := fun t => c857 h h14 t h1 h16 h5 h4
  have h19 : ¬ p true 5 6 := fun t => c755 h h14 _x28 h5 h16 h1 t
  have h20 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h17)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h19)
  exact c474 h h6 h20 _x13 h12 h21 h22
theorem c10963 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : ¬ p false 1 5 := fun t => c612 h h1 h2 t _x9 _x16 _x18
  have h4 : ¬ p false 2 5 := fun t => c732 h h1 h2 t _x13 _x16 _x18
  have h5 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h7 : ¬ p true 4 6 := fun t => c763 h h5 _x28 _x34 t _x39 _x38
  have h8 : ¬ p true 1 4 := fun t => c833 h h5 t _x34 _x36 _x39 _x38
  have h9 : ¬ p true 0 2 := fun t => c293 h t _x22 h5 _x38 _x39 _x36
  have h10 : ¬ p true 0 3 := fun t => c289 h t _x22 h5 h6 _x36 _x39
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c1038 h h9 h10 _x26 _x27 h8 t _x40 h7)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h13 : ¬ p true 1 6 := fun t => c857 h t h5 _x38 h11 _x34 _x36
  have h14 : ¬ p false 1 6 := fun t => c578 h h2 h12 _x18 t _x9 h0
  exact c11 h h14 h13
theorem c10964 (_x18 : p false 3 6) (_x40 : ¬ p true 4 5) (_x7 : ¬ p false 1 2) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p false 3 4 := fun t => c10963 h t _x18 _x40 _x39 _x9 h1 _x22 _x36 _x28 _x13 _x34 _x27 _x26
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : ¬ p false 1 5 := fun t => c10958 h t h4 h0 _x7 _x18 _x9 _x17 _x15 _x22 _x12 _x36 _x28 _x13 _x34 h2 h3
  have h7 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c293 h t _x22 h7 h1 _x39 _x36
  have h9 : ¬ p true 1 6 := fun t => c857 h t h7 h1 h5 _x34 _x36
  have h10 : ¬ p true 5 6 := fun t => c757 h h7 _x28 _x34 h5 _x39 t
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  exact c444 h h3 h11 _x13 _x9 h12 h13
theorem c10965 (_x24 : p true 0 3) (_x31 : ¬ p true 1 5) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 4 6 := fun t => c149 h _x24 _x22 _x28 _x34 t _x39
  have h1 : ¬ p true 1 4 := fun t => c169 h _x24 _x22 t _x34 _x36 _x39
  have h2 : ¬ p true 5 6 := fun t => c273 h _x24 _x22 _x28 _x36 t _x38
  have h3 : ¬ p true 2 5 := fun t => c301 h _x24 _x22 _x32 _x36 t _x38
  exact c1800 h _x25 h1 _x37 h0 _x26 _x31 h3 h2
theorem c10966 (_x24 : ¬ p true 0 3) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x17 : ¬ p false 3 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t _x24)
  have h4 : ¬ p false 5 6 := fun t => c8418 h _x17 t _x28 h3 _x16 _x10 _x29
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 0 2 := fun t => c281 h t _x22 _x29 h0 h5 _x36
  have h7 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h1 t h5 h0
  have h8 : ¬ p true 1 4 := fun t => c827 h _x32 t h1 _x33 h0 h5
  exact c1038 h h6 _x24 h2 _x27 h8 _x37 _x40 h7
theorem c10967 (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 _x39 _x36 h0
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c10966 h t _x32 _x37 _x10 _x16 _x40 _x17 _x22 _x33 _x36 _x28 _x27 _x29)
  have h7 : ¬ p true 4 6 := fun t => c149 h h6 _x22 _x28 h0 t _x39
  have h8 : ¬ p true 2 5 := fun t => c301 h h6 _x22 _x32 _x36 t h3
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10965 h h6 t _x32 _x37 h1 _x39 h3 _x22 _x36 _x28 h0 h5)
  have h10 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h7)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h8)
  have h12 : ¬ p true 0 2 := fun t => c293 h t _x22 h9 h3 _x39 _x36
  have h13 : ¬ p false 0 2 := fun t => c450 h h4 t h11 _x10 h2 h10
  exact c2 h h13 h12
theorem c10968 (_x11 : p false 1 6) (_x10 : p false 1 5) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 0 3 := fun t => c566 h _x6 t _x16 _x19 _x10 _x11
  have h1 : ¬ p false 0 2 := fun t => c446 h _x6 t _x13 _x19 _x10 _x11
  have h2 : ¬ p false 2 5 := fun t => c496 h _x6 _x5 t _x13 _x9 _x11
  exact c7699 h _x18 h2 _x15 h1 _x7 _x11 _x19 _x5 h0 _x6 _x17
theorem c10969 (_x10 : p false 1 5) (_x16 : p false 3 4) (_x18 : ¬ p false 3 6) (_x40 : ¬ p true 4 5) (_x7 : ¬ p false 1 2) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 _x39 h1 h2
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h3)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c10968 h t _x10 _x16 _x18 h0 _x7 h5 _x17 _x15 _x13 h7 h9
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c10967 h h11 t _x10 _x16 _x40 _x39 _x17 _x22 _x33 h1 _x28 _x27 _x29)
  have h13 : ¬ p true 0 2 := fun t => c185 h t _x22 h11 _x39 h12 h2
  have h14 : ¬ p true 5 6 := fun t => c755 h h11 _x28 h2 h12 h6 t
  have h15 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  exact c8501 h h16 _x17 h7 h4 h15 _x13 _x10 _x29
theorem c10970 (_x24 : p true 0 3) (_x10 : ¬ p false 1 5) (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h3 : ¬ p true 0 2 := fun t => c293 h t h1 h2 h0 _x39 _x36
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p true 5 6 := fun t => c273 h _x24 h1 _x28 _x36 t h0
  have h6 : ¬ p true 2 5 := fun t => c289 h _x24 h1 h2 t _x36 _x39
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c10885 h h4 t _x16 h7 _x7 _x10 _x9 _x17 _x1 _x12 _x13 _x5)
  exact c682 h _x6 h9 _x16 _x13 h8 h7
theorem c10971 (_x16 : p false 3 4) (_x40 : ¬ p true 4 5) (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c10962 h t _x17 _x1 _x12 _x28 _x13 _x27 _x29)
  have h7 : ¬ p false 3 6 := fun t => c10964 h t _x40 _x7 h6 h5 _x17 h4 h3 _x12 h2 _x28 _x13 h1 _x27 h0
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h12 : ¬ p false 1 5 := fun t => c10969 h t _x16 h7 _x40 _x7 h6 _x17 h4 h3 h9 _x28 _x13 _x27 _x29
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c763 h h13 _x28 h1 t h6 h8
  have h15 : ¬ p true 1 4 := fun t => c833 h h13 t h1 h2 h6 h8
  have h16 : ¬ p true 0 2 := fun t => c293 h t h3 h13 h8 h6 h2
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h18 : ¬ p true 0 3 := fun t => c10970 h t h12 _x16 _x7 h6 h5 _x17 _x1 _x12 h2 _x28 _x13 h10 h11
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c1038 h h16 h18 h0 _x27 h15 t _x40 h14)
  have h20 : ¬ p true 1 6 := fun t => c857 h t h13 h8 h19 h1 h2
  have h21 : ¬ p true 5 6 := fun t => c757 h h13 _x28 h1 h19 h6 t
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  exact c444 h h11 h17 _x13 h5 h22 h23
theorem c10972 (_x32 : p true 1 6) (_x10 : p false 1 5) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 _x39 h0 h1
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h2)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 2 := fun t => c185 h t _x22 _x32 _x39 _x37 h1
  have h7 : ¬ p true 5 6 := fun t => c755 h _x32 _x28 h1 _x37 h4 t
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  exact c8501 h h9 _x17 h5 h3 h8 _x13 _x10 _x29
theorem c10973 (_x10 : p false 1 5) (_x16 : ¬ p false 3 4) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x7 : ¬ p false 1 2) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 1 6 := fun t => c10972 h t _x10 h0 _x39 _x17 _x22 _x28 _x13 _x27 _x29
  have h7 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c446 h h3 t _x13 _x19 _x10 h7
  have h9 : ¬ p false 2 5 := fun t => c496 h h3 h5 t _x13 h1 h7
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h11 : ¬ p false 4 6 := fun t => c10413 h _x17 _x18 h8 _x15 _x10 t _x16 _x19 h1 _x7 h9 h3 h5
  have h12 : ¬ p true 4 6 := fun t => c165 h h10 _x22 _x29 _x39 t h2
  exact c20 h h11 h12
theorem c10974 (_x40 : ¬ p true 4 5) (_x7 : ¬ p false 1 2) (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10962 h t _x17 _x1 _x12 _x28 _x13 _x27 _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 3 6 := fun t => c10964 h t _x40 _x7 h0 h1 _x17 h3 h4 _x12 h5 _x28 _x13 h6 _x27 h7
  have h11 : ¬ p false 3 4 := fun t => c10971 h t _x40 _x7 _x17 _x1 _x12 _x28 _x13 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 1 5 := fun t => c10973 h t h11 h10 h9 _x7 h0 _x17 h3 h4 _x28 _x13 _x27 _x29
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h13 t)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c1222 h _x1 _x7 h13 t _x12 h11 _x17 h10)
  have h16 : ¬ p true 0 2 := fun t => c293 h t h4 h14 h2 h0 h5
  have h17 : ¬ p true 5 6 := fun t => c757 h h14 _x28 h6 h12 h0 t
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h16)
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  exact c444 h h8 h18 _x13 h1 h15 h19
theorem c10975 (_x40 : p true 4 5) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 1 5 := fun t => c819 h t _x29 _x39 h0 h1 _x40
  have h4 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h1 _x40 t _x39
  have h5 : ¬ p true 0 2 := fun t => c45 h t _x22 _x29 _x38 _x40 h1
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h4)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  exact c442 h h2 h8 _x13 _x9 h6 h7
theorem c10976 (_x10 : p false 1 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h2 : ¬ p true 4 5 := fun t => c10975 h t _x39 h1 h0 _x22 _x28 _x13 _x27 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h4 : ¬ p true 3 4 := fun t => c10972 h _x32 _x10 t _x39 _x17 _x22 _x28 _x13 _x27 _x29
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h4)
  exact c10967 h _x32 h4 _x10 h5 h2 _x39 _x17 _x22 _x33 h3 _x28 _x27 _x29
theorem c10977 (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c10962 h t _x17 _x1 _x12 _x28 _x13 _x27 _x29)
  have h10 : ¬ p true 4 5 := fun t => c10975 h t h9 h8 h7 h0 _x28 _x13 _x27 _x29
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c10974 h h10 t _x17 _x1 _x12 _x28 _x13 _x27 _x29)
  have h13 : ¬ p false 1 6 := fun t => c500 h h4 h6 h11 _x13 h12 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p false 1 5 := fun t => c10976 h t h14 h9 _x17 h0 h1 _x28 _x13 _x27 _x29
  have h16 : p true 1 5 := Classical.byContradiction (fun t => c10 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c763 h h16 _x28 h3 t h9 h7
  have h18 : ¬ p true 1 4 := fun t => c833 h h16 t h3 h2 h9 h7
  have h19 : ¬ p true 3 4 := fun t => c857 h h14 h16 h7 t h3 h2
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h21 : ¬ p true 2 5 := fun t => c3374 h h1 h19 t h16 h9 h18 h10 h17 h7 _x29 h14 h2
  have h22 : ¬ p false 2 5 := fun t => c494 h h4 h6 t h12 h8 h20
  exact c14 h h22 h21
theorem c10978 (_x16 : p false 3 4) (_x10 : p false 1 5) (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 4 := fun t => c612 h h2 h4 _x10 t _x16 h0
  have h6 : ¬ p false 2 5 := fun t => c732 h h2 h4 t _x13 _x16 h0
  have h7 : ¬ p false 5 6 := fun t => c10326 h _x2 _x1 h5 t _x39 _x28 _x12 h6 _x13 _x27 _x29
  have h8 : ¬ p true 5 6 := fun t => c10362 h _x1 h1 h5 t _x39 _x12 h6 _x13 _x27 _x29
  exact c21 h h7 h8
theorem c10979 (_x9 : p false 1 4) (_x37 : p true 3 4) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 0 2 := fun t => c638 h h2 t _x13 h3 _x17 h1
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p true 4 6 := fun t => c161 h h5 _x22 _x29 _x37 t h0
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : ¬ p false 0 4 := fun t => c590 h h2 t _x9 _x10 _x17 h1
  have h9 : ¬ p false 2 5 := fun t => c10691 h _x39 h6 _x9 _x22 _x33 _x17 t _x13 _x27 h7
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c4 h h8 t)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h9 t)
  have h12 : ¬ p true 3 5 := fun t => c31 h h10 _x22 _x28 h11 t _x37
  exact c10321 h h10 h12 _x37 _x40 h5 _x22 _x39 _x33 h11 _x27 _x29
theorem c10980 (_x32 : p true 1 6) (_x9 : ¬ p false 1 4) (_x37 : p true 3 4) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p false 0 2 := fun t => c638 h _x6 t _x13 _x19 _x17 _x18
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p true 4 6 := fun t => c161 h h3 h1 _x29 _x37 t _x36
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c219 h t h3 _x36 _x32 _x29 _x37
  have h7 : ¬ p true 0 3 := fun t => c221 h t h3 _x36 _x32 h0 _x37
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  have h10 : ¬ p false 2 5 := fun t => c710 h _x6 h8 _x13 t _x17 _x18
  exact c10322 h _x10 h8 h5 _x15 _x19 h9 h2 _x1 _x9 _x18 _x12 h10 _x6
theorem c10981 (_x38 : p true 3 5) (_x32 : ¬ p true 1 6) (_x30 : p true 1 4) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 2 5 := fun t => c53 h _x23 _x22 _x30 _x37 _x38 t
  have h1 : ¬ p true 1 5 := fun t => c65 h _x23 _x22 t _x38 _x37 _x34
  exact c1904 h _x26 h1 h0 _x40 _x27 _x32 _x39 _x41
theorem c10982 (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 0 2 := fun t => c638 h h2 t _x13 h3 h0 h1
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : ¬ p false 3 4 := fun t => c10978 h t _x10 h4 _x39 _x1 _x12 _x28 _x13 _x27 _x29
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c161 h h5 h7 _x29 h13 t h9
  have h15 : ¬ p false 1 4 := fun t => c10979 h t h13 _x10 _x40 _x39 h0 h7 h8 _x28 _x13 _x27 _x29
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c10980 h t h15 h13 _x10 h3 h1 h0 h6 _x1 _x12 h9 _x13 h2 _x29
  have h18 : ¬ p true 3 5 := fun t => c10981 h t h17 h16 h14 h13 h5 _x40 _x39 h7 h10 _x27 h11
  have h19 : p true 1 5 := Classical.byContradiction (fun t => c1899 h h11 t h18 _x40 _x27 h17 _x39 h14)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c1894 h h11 t h18 _x40 _x27 h17 _x39 h14)
  have h21 : ¬ p true 5 6 := fun t => c805 h h19 _x29 h13 h10 h9 t
  have h22 : ¬ p true 0 4 := fun t => c59 h t h7 h19 h20 h8 h13
  have h23 : ¬ p true 0 3 := fun t => c61 h t h7 h19 h20 h10 h13
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h22)
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c10326 h h4 _x1 h15 h24 _x39 _x28 _x12 t _x13 _x27 _x29)
  exact c704 h h25 h26 h1 h24 h27 _x13
theorem c10983 (_x9 : p false 1 4) (_x14 : ¬ p false 2 5) (_x16 : p false 3 4) (_x10 : ¬ p false 1 5) (_x2 : ¬ p false 0 2) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c618 h _x6 _x5 _x19 _x9 t _x18
  have h1 : ¬ p false 1 6 := fun t => c616 h _x6 _x5 _x17 _x16 _x9 t
  exact c1174 h _x1 h0 _x10 h1 _x2 _x12 _x14 _x15
theorem c10984 (_x16 : p false 3 4) (_x7 : ¬ p false 1 2) (_x10 : ¬ p false 1 5) (_x19 : p false 4 5) (_x39 : ¬ p true 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 0 2 := fun t => c638 h h1 t _x13 _x19 _x17 h0
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 2 5 := fun t => c732 h h1 h4 t _x13 _x16 h0
  have h6 : ¬ p false 1 4 := fun t => c10983 h t h5 _x16 _x10 h2 _x19 h0 _x17 _x15 _x1 _x12 h1 h4
  have h7 : ¬ p true 5 6 := fun t => c10362 h _x1 _x17 h6 t _x39 _x12 h5 _x13 _x27 _x29
  have h8 : ¬ p false 5 6 := fun t => c10327 h _x1 h6 t _x39 _x7 _x12 h5 _x13 _x27 _x29
  exact c21 h h8 h7
theorem c10985 (_x9 : p false 1 4) (_x41 : ¬ p true 4 6) (_x37 : p true 3 4) (_x31 : p true 1 5) (_x19 : p false 4 5) (_x39 : ¬ p true 3 6) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 0 2 := fun t => c638 h h1 t _x13 _x19 _x17 h0
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : ¬ p false 2 5 := fun t => c10691 h _x39 _x41 _x9 h3 h4 _x17 t _x13 _x27 h6
  have h8 : ¬ p false 0 3 := fun t => c10338 h _x19 t _x1 h2 _x9 h0 _x12 h7 _x13 h1 _x29
  have h9 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  exact c61 h h10 h3 _x31 h9 h5 _x37
theorem c10986 (_x7 : ¬ p false 1 2) (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 5 := fun t => c10982 h t _x40 _x39 _x1 _x12 _x28 _x13 _x27 _x29
  have h1 : p true 1 5 := Classical.byContradiction (fun t => c10 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h6 : ¬ p false 0 2 := fun t => c638 h h4 t _x13 h5 h2 h3
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c10984 h t _x7 h0 h5 _x39 h2 h8 _x1 _x12 _x13 _x27 _x29
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 4 6 := fun t => c161 h h7 h9 _x29 h16 t h11
  have h18 : ¬ p true 5 6 := fun t => c805 h h1 _x29 h16 h12 h11 t
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h21 : ¬ p false 1 4 := fun t => c10985 h t h17 h16 h1 h5 _x39 h2 _x1 _x12 _x13 _x27 _x29
  have h22 : p true 1 4 := Classical.byContradiction (fun t => c9 h h21 t)
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c10327 h _x1 h21 h20 _x39 _x7 _x12 t _x13 _x27 _x29)
  have h24 : ¬ p false 0 3 := fun t => c690 h h4 t h2 h23 _x13 h19
  have h25 : ¬ p false 0 4 := fun t => c10751 h h19 t h15 h21 _x1 _x12 h2 h23 _x13 h4 h14
  have h26 : p true 0 3 := Classical.byContradiction (fun t => c3 h h24 t)
  have h27 : p true 0 4 := Classical.byContradiction (fun t => c4 h h25 t)
  exact c10720 h _x28 h7 h27 h16 _x39 h26 h17 h22 h9 h10 _x27 _x29
theorem c10987 (_x16 : p false 3 4) (_x7 : p false 1 2) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x18 : p false 3 6) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 5 := fun t => c732 h h0 h2 t _x13 _x16 _x18
  have h4 : ¬ p false 1 4 := fun t => c10961 h _x16 _x7 _x19 _x18 t _x1 _x12 _x13 h0 h2
  exact c10480 h _x23 _x15 _x1 h4 _x16 _x7 _x12 h3 _x13 _x27 _x29
theorem c10988 (_x40 : ¬ p true 4 5) (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h2 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h9 : ¬ p false 0 2 := fun t => c638 h h5 t _x13 h8 h1 h0
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h11 : ¬ p false 1 5 := fun t => c10982 h t _x40 _x39 _x1 _x12 _x28 _x13 _x27 _x29
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c10986 h t _x40 _x39 _x1 _x12 _x28 _x13 _x27 _x29)
  have h14 : ¬ p false 1 6 := fun t => c500 h h5 h7 h8 _x13 h13 t
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p false 3 4 := fun t => c10987 h t h13 h10 h8 h0 h2 _x1 _x12 _x13 _x27 _x29
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 4 6 := fun t => c161 h h10 h3 _x29 h17 t h4
  have h19 : ¬ p true 0 4 := fun t => c219 h t h10 h4 h15 _x29 h17
  have h20 : ¬ p false 1 4 := fun t => c10985 h t h18 h17 h12 h8 _x39 h1 _x1 _x12 _x13 _x27 _x29
  have h21 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h19)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c10508 h h8 h2 _x1 h20 h17 h13 _x12 t _x13 h5 h7)
  exact c710 h h5 h21 _x13 h22 h1 h0
theorem c10989 (_x9 : p false 1 4) (_x16 : p false 3 4) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 2 5 := fun t => c732 h _x6 h3 t _x13 _x16 _x18
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 0 4 := fun t => c37 h t h1 _x29 h0 h5 _x40
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : ¬ p false 1 5 := fun t => c590 h _x6 h7 _x9 t _x17 _x18
  have h9 : ¬ p false 1 6 := fun t => c616 h _x6 h3 _x17 _x16 _x9 t
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : ¬ p true 4 6 := fun t => c799 h h10 _x29 h0 _x36 t _x40
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c642 h h3 t _x13 h12 _x18 _x17
  have h14 : ¬ p false 1 3 := fun t => c614 h _x6 h3 _x17 t _x9 h12
  exact c1174 h _x1 h14 h8 h9 h13 _x12 h4 _x15
theorem c10990 (_x16 : p false 3 4) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c732 h h3 h5 t _x13 _x16 h0
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 0 4 := fun t => c37 h t h1 _x29 h2 h7 _x40
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c10989 h t _x16 _x40 h0 _x17 _x15 _x1 _x12 _x36 _x13 h3 _x29
  have h11 : ¬ p true 5 6 := fun t => c10362 h _x1 _x17 h10 t _x39 _x12 h6 _x13 _x27 _x29
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 0 2 := fun t => c636 h h5 t _x13 _x16 h0 h12
  exact c10325 h _x15 h9 h5 _x16 h13 _x1 h10 h12 h0 _x12 h6 h3
theorem c10991 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x39 : ¬ p true 3 6) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h1 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h0 t _x40 _x37
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : ¬ p false 0 4 := fun t => c590 h h4 t _x9 _x10 _x17 h3
  have h7 : ¬ p false 0 2 := fun t => c442 h h4 t _x13 _x9 _x10 h2
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h6 t)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h10 : ¬ p true 4 6 := fun t => c157 h h8 _x22 _x29 _x33 h0 t
  have h11 : ¬ p true 1 6 := fun t => c179 h h8 _x22 t h0 _x33 _x37
  have h12 : ¬ p true 3 5 := fun t => c25 h h8 _x22 _x28 _x33 t _x40
  have h13 : ¬ p true 2 5 := fun t => c37 h h8 _x22 _x29 _x33 t _x40
  have h14 : ¬ p true 1 5 := fun t => c69 h h9 _x22 t _x40 _x37 _x33
  exact c1909 h h5 h14 h13 h12 _x27 h11 _x39 h10
theorem c10992 (_x31 : p true 1 5) (_x21 : p false 5 6) (_x37 : p true 3 4) (_x40 : p true 4 5) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c69 h t _x22 _x31 _x40 _x37 _x33
  have h1 : ¬ p true 4 6 := fun t => c799 h _x31 _x29 _x33 _x36 t _x40
  have h2 : ¬ p true 0 3 := fun t => c67 h t _x22 _x31 _x40 _x34 _x33
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h4 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h1)
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  exact c644 h h5 h3 _x13 h4 _x21 _x17
theorem c10993 (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c10988 h t _x39 _x1 _x12 _x28 _x13 _x27 _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h5 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h6 : ¬ p false 3 4 := fun t => c10990 h t h3 _x39 h2 h5 _x1 _x12 h4 _x13 _x27 _x29
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h4 t h3 h7
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p true 1 5 := fun t => c10992 h t h10 h7 h3 h2 h1 h0 h4 _x13 h8 _x29
  have h12 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h11)
  have h13 : ¬ p false 1 4 := fun t => c10991 h h12 t h7 h3 _x39 h2 h1 h0 _x28 _x13 _x27 _x29
  have h14 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h15 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c10326 h _x2 _x1 h13 h10 _x39 _x28 _x12 t _x13 _x27 _x29)
  have h18 : ¬ p true 3 5 := fun t => c45 h h16 h1 _x29 t h3 h8
  have h19 : ¬ p true 4 6 := fun t => c161 h h16 h1 _x29 h7 t h4
  have h20 : ¬ p false 0 4 := fun t => c710 h h15 t _x13 h17 h2 h14
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c10719 h h11 h18 t h16 h7 _x39 h19 h1 _x27 _x29)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  exact c219 h h22 h16 h4 h21 _x29 h7
theorem c10994 (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h1 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c10988 h t _x39 _x1 _x12 _x28 _x13 _x27 _x29)
  have h11 : ¬ p false 3 4 := fun t => c10990 h t h10 _x39 h0 h1 _x1 _x12 h4 _x13 _x27 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h4 t h10 h12
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p true 1 5 := fun t => c10992 h t h14 h12 h10 h0 h2 h3 h4 _x13 h5 _x29
  have h16 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h17 : ¬ p false 1 4 := fun t => c10991 h h16 t h12 h10 _x39 h0 h2 h3 _x28 _x13 _x27 _x29
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c10993 h t _x39 _x1 _x12 _x28 _x13 _x27 _x29)
  have h19 : ¬ p false 1 2 := fun t => c314 h h6 h18 t h16 h0 h9
  have h20 : ¬ p false 4 6 := fun t => c642 h h8 h18 _x13 t h9 h0
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c10327 h _x1 h17 h14 _x39 h19 _x12 t _x13 _x27 _x29)
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : ¬ p false 0 4 := fun t => c710 h h6 t _x13 h21 h0 h9
  have h24 : ¬ p true 0 4 := fun t => c157 h t h2 _x29 h3 h4 h22
  exact c4 h h23 h24
theorem c10995 (_x31 : ¬ p true 1 5) (_x24 : p true 0 3) (_x23 : p true 0 2) (_x32 : p true 1 6) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 4 := fun t => c169 h _x24 _x22 t _x34 _x36 _x39
  have h1 : ¬ p true 4 6 := fun t => c165 h _x23 _x22 _x29 _x39 t _x34
  have h2 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 _x39 _x36 _x34
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : ¬ p true 3 5 := fun t => c10965 h _x24 _x31 _x32 _x37 h2 _x39 t _x22 _x36 _x28 _x34 h3
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c1801 h h2 h0 _x37 h1 h3 _x31 t h4)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c1799 h h2 h0 _x37 h1 h3 _x31 h4 t)
  exact c285 h _x23 _x22 _x29 _x39 h6 h5
theorem c10996 (_x23 : p true 0 2) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c616 h h1 h3 _x17 h0 _x9 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 _x39 _x36 h6
  have h8 : ¬ p true 4 6 := fun t => c165 h _x23 _x22 _x29 _x39 t h6
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p false 0 3 := fun t => c570 h h1 t _x17 _x10 _x9 h9
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c169 h h11 _x22 t h6 _x36 _x39
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10995 h t h11 _x23 h5 _x37 _x39 _x22 _x36 _x28 h6 _x29)
  have h14 : ¬ p true 3 5 := fun t => c293 h _x23 _x22 h13 t _x39 _x36
  have h15 : ¬ p true 5 6 := fun t => c297 h _x23 _x22 h13 t _x39 _x33
  have h16 : ¬ p true 2 5 := fun t => c289 h h11 _x22 h13 t _x36 _x39
  exact c1798 h h7 h12 _x37 h8 h2 h16 h14 h15
theorem c10997 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 6 := fun t => c616 h h1 h3 _x17 h0 _x9 t
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h4 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p true 0 4 := fun t => c163 h t _x22 _x29 _x39 h6 h7
  have h9 : ¬ p true 0 2 := fun t => c10996 h t _x10 _x9 _x37 _x39 _x17 _x22 _x33 h6 _x28 _x27 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p false 0 3 := fun t => c92 h t h10 _x13 _x9 _x10 _x17
  have h12 : ¬ p false 5 6 := fun t => c634 h h1 h10 _x13 h0 _x17 t
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h11 t)
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h15 : ¬ p true 4 6 := fun t => c149 h h13 _x22 _x28 h7 t _x39
  have h16 : ¬ p true 1 4 := fun t => c169 h h13 _x22 t h7 h6 _x39
  have h17 : ¬ p true 1 5 := fun t => c295 h h13 _x22 t h14 h6 _x33
  have h18 : ¬ p true 3 5 := fun t => c273 h h13 _x22 _x28 h6 h14 t
  have h19 : ¬ p true 2 5 := fun t => c307 h h13 _x22 h5 h14 t _x33
  exact c1801 h h8 h16 _x37 h15 h2 h17 h19 h18
theorem c10998 (_x2 : ¬ p false 0 2) (_x10 : ¬ p false 1 5) (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 5 := Classical.byContradiction (fun t => c10 h _x10 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 1 6 := fun t => c616 h h2 h4 _x17 h1 _x9 t
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p true 0 4 := fun t => c163 h t h7 _x29 _x39 _x36 h6
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : ¬ p true 4 6 := fun t => c165 h h10 h7 _x29 _x39 t h6
  have h12 : ¬ p true 3 5 := fun t => c293 h h10 h7 h0 t _x39 _x36
  have h13 : ¬ p true 5 6 := fun t => c297 h h10 h7 h0 t _x39 h9
  have h14 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h16 : ¬ p false 1 3 := fun t => c614 h h2 h4 _x17 t _x9 h14
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c1174 h _x1 h16 _x10 h5 _x2 _x12 t _x15)
  have h18 : ¬ p false 0 3 := fun t => c682 h h2 t h1 _x13 h17 h15
  have h19 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h20 : ¬ p true 1 4 := fun t => c169 h h19 h7 t h6 _x36 _x39
  have h21 : ¬ p true 2 5 := fun t => c289 h h19 h7 h0 t _x36 _x39
  exact c1798 h h8 h20 _x37 h11 h3 h21 h12 h13
theorem c10999 (_x9 : p false 1 4) (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10994 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h4 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 1 6 := fun t => c616 h h9 h11 h3 h0 _x9 t
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  have h14 : ¬ p false 1 5 := fun t => c10997 h t _x9 _x37 h2 h3 h5 h6 _x28 _x13 _x27 _x29
  have h15 : p true 1 5 := Classical.byContradiction (fun t => c10 h h14 t)
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c10998 h t h14 _x9 _x37 h2 h3 h4 _x1 _x12 h7 _x13 _x27 _x29)
  have h17 : ¬ p false 1 3 := fun t => c90 h h11 h16 _x13 _x9 t h3
  have h18 : ¬ p false 5 6 := fun t => c634 h h9 h16 _x13 h0 h3 t
  have h19 : ¬ p false 3 6 := fun t => c638 h h9 h16 _x13 h1 h3 t
  have h20 : ¬ p false 1 2 := fun t => c74 h h11 h16 t _x9 h0 h3
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c1377 h _x1 h20 h17 h14 h4 h19 t h18)
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h23 : ¬ p false 2 5 := fun t => c646 h h9 h16 t h3 h0 h21
  have h24 : ¬ p true 4 6 := fun t => c793 h h15 _x29 h6 h8 t h22
  have h25 : ¬ p true 1 4 := fun t => c829 h h15 t h8 h6 h2 h22
  have h26 : ¬ p true 2 5 := fun t => c3142 h h25 h6 h13 _x40 h22 h15 h2 h7 h24 t _x29
  exact c14 h h23 h26
theorem c11000 (_x2 : ¬ p false 0 2) (_x10 : p false 1 5) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : ¬ p true 4 6 := fun t => c165 h h5 h0 _x29 _x39 t h1
  have h7 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c10359 h _x10 _x3 _x15 _x16 _x1 _x2 h7 _x9 _x12 t h2 h4)
  exact c690 h h2 _x3 _x17 h8 _x13 h7
theorem c11001 (_x2 : p false 0 2) (_x9 : ¬ p false 1 4) (_x16 : p false 3 4) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x1 : ¬ p false 0 1) (_x33 : p true 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h4 : ¬ p true 0 3 := fun t => c169 h t h2 h3 h1 h0 _x39
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p true 0 4 := fun t => c163 h t h2 _x29 _x39 h0 h1
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h6)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c634 h h8 _x2 _x13 _x16 _x17 t
  have h12 : ¬ p false 2 5 := fun t => c10762 h _x16 _x28 _x2 h5 h7 _x9 _x1 _x33 _x17 t _x13 h8 h10
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 2 5 := Classical.byContradiction (fun t => c14 h h12 t)
  exact c825 h h3 _x29 _x39 h13 h14 h1
theorem c11002 (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c10994 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h3 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 1 4 := fun t => c10999 h t _x37 _x40 _x1 _x12 _x28 _x13 _x27 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : ¬ p true 0 3 := fun t => c169 h t h4 h11 h7 h6 h1
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h12)
  have h14 : ¬ p false 0 2 := fun t => c11001 h t h10 h9 h1 h2 _x1 h5 _x28 _x13 _x27 _x29
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p false 1 5 := fun t => c11000 h h14 t h13 h10 h9 h1 h2 h3 _x1 _x12 _x13 _x27 _x29
  have h17 : ¬ p true 4 6 := fun t => c165 h h15 h4 _x29 h1 t h7
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h16 t)
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h17)
  have h20 : ¬ p true 5 6 := fun t => c829 h h18 h11 h7 h5 h1 t
  have h21 : ¬ p false 2 5 := fun t => c690 h h8 h13 h2 t _x13 h19
  have h22 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h20)
  exact c10320 h h9 h3 h0 h13 h14 _x1 h10 h22 _x12 h21 h8 _x29
theorem c11003 (_x32 : p true 1 6) (_x10 : p false 1 5) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p true 0 2 := fun t => c185 h t _x22 _x32 _x39 _x37 _x34
  have h1 : ¬ p true 0 3 := fun t => c181 h t _x22 _x32 _x36 _x34 _x37
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  exact c92 h h3 h2 _x13 _x9 _x10 _x17
theorem c11004 (_x10 : p false 1 5) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c590 h _x6 _x4 _x9 _x10 _x17 t
  have h1 : ¬ p true 1 6 := fun t => c11003 h t _x10 _x9 _x37 _x39 _x17 _x22 _x36 _x13 _x34
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c616 h _x6 _x5 _x17 t _x9 h2
  have h4 : ¬ p false 1 2 := fun t => c500 h _x6 _x5 _x19 _x13 t h2
  have h5 : ¬ p false 0 2 := fun t => c446 h _x6 t _x13 _x19 _x10 h2
  have h6 : ¬ p false 2 5 := fun t => c496 h _x6 _x5 t _x13 _x9 h2
  have h7 : ¬ p false 0 3 := fun t => c574 h _x6 t _x17 _x19 _x9 h2
  have h8 : ¬ p false 1 3 := fun t => c604 h _x6 _x4 _x19 _x17 t h2
  exact c1425 h h5 h4 h6 _x15 h7 h8 h3 h0
theorem c11005 (_x16 : p false 3 4) (_x21 : p false 5 6) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 6 := fun t => c616 h _x6 _x5 _x17 _x16 _x9 t
  have h1 : ¬ p false 0 2 := fun t => c634 h _x6 t _x13 _x16 _x17 _x21
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  exact c185 h h3 _x22 h2 _x39 _x37 _x34
theorem c11006 (_x2 : ¬ p false 0 2) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x9 : p false 1 4) (_x37 : p true 3 4) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p true 1 6 := fun t => c185 h h0 _x22 t _x39 _x37 _x34
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p false 1 2 := fun t => c500 h _x6 _x5 _x19 _x13 t h2
  have h4 : ¬ p false 3 6 := fun t => c592 h _x5 _x4 _x9 h2 t _x17
  have h5 : ¬ p false 2 5 := fun t => c496 h _x6 _x5 t _x13 _x9 h2
  have h6 : ¬ p false 0 3 := fun t => c574 h _x6 t _x17 _x19 _x9 h2
  exact c1425 h _x2 h3 h5 _x15 h6 _x8 _x16 h4
theorem c11007 (_x9 : p false 1 4) (_x37 : p true 3 4) (_x40 : ¬ p true 4 5) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x15 : ¬ p false 2 6) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x27 : ¬ p true 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p false 1 5 := fun t => c11004 h t _x9 _x37 h0 h1 _x39 _x17 _x15 _x22 _x36 _x13 _x34 h2 _x5
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h3 t)
  have h5 : ¬ p true 5 6 := fun t => c757 h h4 _x28 _x34 _x37 _x39 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p false 1 3 := fun t => c586 h h2 h1 _x9 t _x17 h6
  have h8 : ¬ p false 3 4 := fun t => c11005 h t h6 _x9 _x37 _x39 _x17 _x22 _x13 _x34 h2 _x5
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c11006 h t h8 h7 _x9 _x37 h0 h1 _x39 _x17 _x15 _x22 _x13 _x34 h2 _x5)
  have h10 : ¬ p false 1 6 := fun t => c444 h _x5 h9 _x13 _x9 t h6
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c185 h t _x22 h11 _x39 _x37 _x34
  have h13 : ¬ p true 0 3 := fun t => c181 h t _x22 h11 _x36 _x34 _x37
  have h14 : ¬ p true 2 5 := fun t => c853 h h11 h4 t _x34 _x37 _x39
  have h15 : ¬ p true 3 5 := fun t => c857 h h11 h4 t _x37 _x34 _x36
  exact c1087 h h12 h13 _x25 _x27 h14 h15 _x40 h5
theorem c11008 (_x41 : p true 4 6) (_x32 : p true 1 6) (_x23 : ¬ p true 0 2) (_x24 : ¬ p true 0 3) (_x30 : p true 1 4) (_x37 : p true 3 4) (_x25 : ¬ p true 0 4) (_x39 : p true 3 6) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 2 5 := Classical.byContradiction (fun t => c4474 h _x33 _x29 t _x39 _x37 _x32 _x41 _x36 h0 _x30)
  have h2 : p true 1 5 := Classical.byContradiction (fun t => c10765 h _x32 t _x29 _x37 _x28 _x23 _x39 _x24 _x25 _x36 _x41 _x30 _x33 _x27)
  exact c823 h h2 _x29 _x39 _x41 h0 h1
theorem c11009 (_x32 : p true 1 6) (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c10994 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h8 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h9 : ¬ p true 0 4 := fun t => c163 h t h7 _x29 h2 h6 h5
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c11002 h t _x40 _x1 _x12 _x28 _x13 _x27 _x29)
  have h11 : ¬ p false 1 4 := fun t => c11007 h t h10 _x40 h9 h2 h1 h8 h7 h6 _x28 _x13 h5 _x27 h4
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : ¬ p true 0 2 := fun t => c173 h t h7 h12 h10 h2 h6
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c11001 h h14 h11 t h2 h1 _x1 h0 _x28 _x13 _x27 _x29
  have h16 : ¬ p true 0 3 := fun t => c169 h t h7 h12 h5 h6 h2
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h20 : ¬ p true 4 6 := fun t => c11008 h t _x32 h13 h16 h12 h10 h9 h2 h0 h6 _x28 _x27 _x29
  have h21 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h22 : ¬ p false 5 6 := fun t => c644 h h17 h14 _x13 h21 t h1
  have h23 : ¬ p false 2 5 := fun t => c10751 h h21 h18 h15 h11 _x1 _x12 h1 t _x13 h19 h4
  have h24 : p true 5 6 := Classical.byContradiction (fun t => c21 h h22 t)
  have h25 : p true 2 5 := Classical.byContradiction (fun t => c14 h h23 t)
  exact c803 h _x32 _x29 h10 h5 h25 h24
theorem c11010 (_x40 : ¬ p true 4 5) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c10994 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h4 : ¬ p true 0 4 := fun t => c163 h t h2 _x29 h3 h0 h1
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h6 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c11002 h t _x40 _x1 _x12 _x28 _x13 _x27 _x29)
  have h12 : ¬ p false 1 4 := fun t => c11007 h t h11 _x40 h4 h3 h5 h6 h2 h0 _x28 _x13 h1 _x27 h9
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c169 h t h2 h13 h1 h0 h3
  have h15 : ¬ p true 0 2 := fun t => c173 h t h2 h13 h11 h3 h0
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p true 1 6 := fun t => c11009 h t _x40 _x1 _x12 _x28 _x13 _x27 _x29
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 1 5 := fun t => c446 h h7 h16 _x13 h10 t h18
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p true 5 6 := fun t => c757 h h20 _x28 h1 h11 h3 t
  have h22 : ¬ p true 3 5 := fun t => c833 h h20 h13 h1 h0 h3 t
  have h23 : ¬ p true 2 5 := fun t => c841 h h20 h13 h11 h3 h0 t
  exact c1087 h h15 h14 h4 _x27 h23 h22 _x40 h21
theorem c11011 (_x37 : ¬ p true 3 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c10994 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c11010 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h3 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h1 h2 t h0
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h6 : ¬ p true 1 5 := fun t => c819 h t _x29 h0 h5 h1 h2
  have h7 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h6)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h9 : ¬ p false 2 6 := fun t => c10954 h t _x1 _x12 _x28 _x13 _x27 _x29
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h14 : ¬ p false 1 4 := fun t => c10997 h h7 t _x37 h0 h8 h10 h11 _x28 _x13 _x27 _x29
  have h15 : ¬ p false 0 2 := fun t => c634 h h12 t _x13 h13 h8 h4
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h14 t)
  have h17 : ¬ p false 0 3 := fun t => c11000 h h15 h7 t h14 h13 h0 h8 h9 _x1 _x12 _x13 _x27 _x29
  have h18 : ¬ p true 0 3 := fun t => c169 h t h10 h16 h1 h5 h0
  exact c3 h h17 h18
theorem c11012 (_x9 : p false 1 4) (_x37 : p true 3 4) (_x21 : p false 5 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x17 : p false 3 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 1 5 := fun t => c819 h t _x29 _x39 _x36 h0 _x40
  have h2 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 1 6 := fun t => c11003 h t h2 _x9 _x37 _x39 _x17 _x22 _x36 _x13 h0
  have h7 : ¬ p false 0 2 := fun t => c442 h h3 t _x13 _x9 h2 _x21
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h6)
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h10 : ¬ p false 2 5 := fun t => c496 h h3 h5 t _x13 _x9 h8
  have h11 : ¬ p true 2 5 := fun t => c41 h h9 _x22 _x29 _x37 _x40 t
  exact c14 h h10 h11
theorem c11013 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c10977 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c10994 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h6 : ¬ p true 0 4 := fun t => c163 h t h3 _x29 h5 h1 h2
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c11010 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h8 : ¬ p true 1 5 := fun t => c819 h t _x29 h5 h1 h2 h7
  have h9 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h2 h7 t h5
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : p true 3 4 := Classical.byContradiction (fun t => c11011 h t _x1 _x12 _x28 _x13 _x27 _x29)
  have h12 : ¬ p false 1 4 := fun t => c11012 h t h11 h10 h7 h5 h4 h3 h1 _x13 _x27 _x29
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c169 h t h3 h13 h2 h1 h5
  have h15 : ¬ p true 0 2 := fun t => c173 h t h3 h13 h11 h5 h1
  have h16 : ¬ p true 2 5 := fun t => c10442 h h7 h11 h3 h13 h5 _x28 h0 t _x29
  have h17 : ¬ p true 3 5 := fun t => c781 h h13 _x28 h1 h5 t h7
  exact c1090 h h15 h14 h6 _x27 h8 h16 h17 h9
theorem c11014 (_x2 : ¬ p false 0 2) (_x41 : ¬ p true 4 6) (_x37 : ¬ p true 3 4) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 5 6 := fun t => c516 h h3 _x1 _x9 h4 _x18 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 1 4 := fun t => c817 h t _x29 h1 h6 _x36 h0
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 1 5 := fun t => c612 h h8 h3 t _x9 h4 _x18
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h9 t)
  have h11 : ¬ p false 1 2 := fun t => c146 h h8 _x1 t _x13 h4 _x18
  have h12 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h13 : ¬ p true 0 1 := fun t => c281 h h12 t _x29 h1 h6 _x36
  have h14 : ¬ p true 0 3 := fun t => c345 h t h12 _x36 h6 h10 _x29
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c1043 h h13 h14 h2 _x27 h7 _x37 t _x41)
  have h17 : ¬ p false 2 6 := fun t => c168 h h15 _x1 _x9 _x13 t _x18
  have h18 : ¬ p true 1 6 := fun t => c815 h t _x29 h1 h16 h0 _x36
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c1527 h _x2 h11 _x12 h17 h9 _x17 t h5)
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  exact c538 h h3 _x1 h20 _x18 h4 h19
theorem c11015 (_x37 : ¬ p true 3 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h10 : ¬ p false 5 6 := fun t => c516 h h8 h2 h0 h9 _x18 t
  have h11 : ¬ p false 1 5 := fun t => c612 h h6 h8 t h0 h9 _x18
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : ¬ p true 1 4 := fun t => c817 h t _x29 h1 h12 h4 h5
  have h15 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h5 t h12 h1
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c11014 h t h15 _x37 _x18 h0 _x17 h2 _x12 h4 _x13 _x27 _x29)
  have h17 : ¬ p false 1 6 := fun t => c184 h h16 h2 t _x18 h9 _x13
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h19 : ¬ p true 4 5 := fun t => c791 h h18 _x29 h3 h5 t h12
  exact c3936 h h4 h13 _x28 h12 _x29 h14 _x37 h3 h18 h19 h1 h15
theorem c11017 (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x15 : ¬ p false 2 6) (_x8 : ¬ p false 1 3) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 2 := fun t => c382 h _x6 _x1 t _x13 _x19 _x21
  have h1 : ¬ p false 0 3 := fun t => c520 h t _x1 _x9 _x19 _x21 _x18
  have h2 : ¬ p false 2 5 := fun t => c394 h _x6 _x1 _x9 _x13 t _x21
  exact c1426 h _x2 h0 h2 _x15 h1 _x8 _x16 _x17
theorem c11018 (_x10 : p false 1 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h4 : ¬ p false 1 3 := fun t => c618 h h0 h2 _x19 h3 t _x18
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p false 2 6 := fun t => c492 h h0 h2 _x10 h3 _x13 t
  have h10 : ¬ p false 3 4 := fun t => c530 h h0 _x1 _x10 _x19 t _x18
  have h11 : ¬ p false 5 6 := fun t => c11017 h t h10 h9 h4 _x19 _x2 _x18 h3 _x17 _x1 _x13 h0
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 1 6 := fun t => c755 h t _x28 h8 _x37 h6 h12
  have h14 : ¬ p true 0 4 := fun t => c667 h t h5 h7 h12 h6 _x37
  have h15 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h8 t h12 h6
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h19 : ¬ p false 1 2 := fun t => c500 h h0 h2 _x19 _x13 t h16
  have h20 : ¬ p false 2 5 := fun t => c422 h h2 _x1 h16 h18 _x13 t
  have h21 : ¬ p false 0 3 := fun t => c578 h h2 t _x18 h16 h3 _x19
  exact c5154 h _x2 h4 h20 _x1 h17 h9 h10 h16 _x19 h21 h19
theorem c11019 (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 3 := fun t => c618 h h3 h5 _x19 h0 t _x18
  have h7 : ¬ p false 1 5 := fun t => c11018 h t _x19 _x2 _x37 _x18 _x17 _x1 _x28 _x13 _x27 _x29
  have h8 : p true 1 5 := Classical.byContradiction (fun t => c10 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c805 h h8 _x29 _x37 h2 h1 t
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c396 h h5 _x1 h0 _x13 t h10
  have h12 : ¬ p false 3 4 := fun t => c516 h h5 _x1 h0 t _x18 h10
  exact c11017 h h10 h12 h11 h6 _x19 _x2 _x18 h0 _x17 _x1 _x13 h3
theorem c11020 (_x2 : ¬ p false 0 2) (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 3 4 := Classical.byContradiction (fun t => c11015 h t h0 _x17 _x12 _x28 _x13 _x27 _x29)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c11019 h t _x2 h1 h0 _x17 h4 _x28 _x13 _x27 _x29
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 h5 t h11 h3
  have h13 : ¬ p true 1 6 := fun t => c815 h t _x29 h3 h11 h6 h5
  have h14 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h5 t h11 h1
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : ¬ p false 1 2 := fun t => c384 h h9 h4 t _x13 h15 h17
  have h19 : ¬ p false 2 5 := fun t => c422 h h9 h4 h16 h15 _x13 t
  have h20 : ¬ p false 2 6 := fun t => c396 h h9 h4 h2 _x13 t h17
  exact c10302 h _x2 h20 h4 h14 h2 h17 _x39 h18 _x12 h19 h7 _x29
theorem c11021 (_x10 : p false 1 5) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 6 := fun t => c446 h _x6 _x2 _x13 _x19 _x10 t
  have h1 : ¬ p false 5 6 := fun t => c442 h _x6 _x2 _x13 _x9 _x10 t
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h h0 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c21 h h1 t)
  exact c755 h h2 _x28 _x34 _x37 _x38 h3
theorem c11022 (_x31 : p true 1 5) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 5 6 := fun t => c805 h _x31 _x29 _x37 _x34 _x36 t
  have h3 : ¬ p true 1 6 := fun t => c857 h t _x31 _x38 _x37 _x34 _x36
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h2)
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  exact c444 h h1 _x2 _x13 _x9 h5 h4
theorem c11023 (_x39 : ¬ p true 3 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c11015 h t h5 _x17 _x12 _x28 _x13 _x27 _x29)
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c11020 h t _x39 _x17 _x12 _x28 _x13 _x27 _x29)
  have h8 : ¬ p true 1 5 := fun t => c11022 h t h7 h6 h0 h1 h2 _x13 h3 _x29
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h8)
  have h10 : ¬ p false 5 6 := fun t => c442 h h4 h7 _x13 h0 h9 t
  have h11 : ¬ p false 4 5 := fun t => c11021 h h9 t h7 h6 h0 h1 _x28 _x13 h3 h4
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  exact c789 h _x29 _x28 h2 h12 h13 h6
theorem c11024 (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x10 : p false 1 5) (_x19 : p false 4 5) (_x18 : ¬ p false 3 6) (_x16 : p false 3 4) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 1 2 := fun t => c382 h _x6 _x1 t _x13 _x19 _x21
  have h1 : ¬ p false 2 5 := fun t => c394 h _x6 _x1 _x9 _x13 t _x21
  have h2 : ¬ p false 1 3 := fun t => c502 h _x6 _x1 t _x16 _x19 _x21
  exact c10424 h _x10 h2 _x15 _x18 _x17 _x21 _x16 _x9 h0 h1 _x13 _x6
theorem c11025 (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x18 : ¬ p false 3 6) (_x37 : ¬ p true 3 4) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c492 h h6 h8 _x10 h2 _x13 t
  have h10 : ¬ p false 5 6 := fun t => c11024 h t h9 _x10 h0 _x18 h1 h2 _x17 _x1 _x13 h6
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c817 h t _x29 h3 h11 h4 h5
  have h13 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h5 t h11 h3
  have h14 : ¬ p true 0 1 := fun t => c281 h _x23 t _x29 h3 h11 h4
  have h15 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c1043 h h14 t h7 _x27 h12 _x37 _x40 h13)
  have h17 : ¬ p false 1 2 := fun t => c490 h h6 h8 _x10 t _x13 h15
  have h18 : ¬ p true 1 6 := fun t => c321 h h16 _x23 _x28 t h11 h3
  have h19 : ¬ p false 1 6 := fun t => c10968 h t _x10 h1 _x18 h0 h17 h2 _x17 h9 _x13 h6 h8
  exact c11 h h19 h18
theorem c11026 (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x18 : ¬ p false 3 6) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h10 : ¬ p false 1 5 := fun t => c11025 h t _x40 h0 _x18 _x37 _x17 _x1 _x28 _x13 _x27 _x29
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c833 h h11 t h5 h4 _x39 h3
  have h13 : ¬ p true 4 6 := fun t => c763 h h11 _x28 h5 t _x39 h3
  have h14 : ¬ p true 0 1 := fun t => c293 h h0 t h11 h3 _x39 h4
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c1043 h h14 t h7 _x27 h12 _x37 _x40 h13)
  have h16 : ¬ p true 5 6 := fun t => c317 h h15 h0 _x28 h11 t _x39
  have h17 : ¬ p true 1 6 := fun t => c341 h h15 h0 h4 t h11 h3
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h16)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h20 : ¬ p false 2 6 := fun t => c396 h h8 _x1 h2 _x13 t h18
  have h21 : ¬ p false 1 2 := fun t => c382 h h6 _x1 t _x13 h9 h18
  have h22 : ¬ p false 2 5 := fun t => c394 h h6 _x1 h2 _x13 t h18
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c7699 h _x18 h22 h20 _x2 h21 h19 h9 h8 t h6 _x17)
  exact c548 h h23 _x1 h19 h18 h9 h1
theorem c11027 (_x2 : ¬ p false 0 2) (_x18 : ¬ p false 3 6) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c11026 h t _x2 _x18 _x37 _x39 _x17 _x1 _x28 _x13 _x27 _x29)
  have h10 : ¬ p true 1 5 := fun t => c819 h t _x29 _x39 h3 h4 h9
  have h11 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h4 h9 t _x39
  have h12 : ¬ p true 0 4 := fun t => c661 h t h8 h3 _x39 h2 h9
  have h13 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 h3 t h9 h2
  have h14 : ¬ p true 1 6 := fun t => c815 h t _x29 h2 h9 h4 h3
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h12)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h13)
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h20 : ¬ p false 2 6 := fun t => c492 h h5 h7 h15 h1 _x13 t
  have h21 : ¬ p false 2 5 := fun t => c394 h h5 _x1 h1 _x13 t h16
  have h22 : ¬ p false 1 2 := fun t => c10469 h h16 h17 h20 _x17 _x18 _x1 t h21 _x13 h5 h7
  have h23 : ¬ p false 1 3 := fun t => c504 h h7 _x1 t h0 h18 h16
  exact c10425 h h19 h23 h20 _x18 _x17 h16 h0 h1 h22 h21 _x13 h7
theorem c11028 (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : p true 3 6 := Classical.byContradiction (fun t => c11023 h t _x17 _x12 _x28 _x13 _x27 _x29)
  have h3 : ¬ p false 3 6 := fun t => c11015 h _x37 t _x17 _x12 _x28 _x13 _x27 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c11027 h t h3 _x37 h2 _x17 h1 _x28 _x13 _x27 _x29)
  have h5 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h6 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h11 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h12 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c492 h h11 h13 _x10 h6 _x13 t
  have h15 : ¬ p false 5 6 := fun t => c442 h h11 h4 _x13 h6 _x10 t
  have h16 : ¬ p false 1 6 := fun t => c446 h h11 h4 _x13 h0 _x10 t
  have h17 : ¬ p true 0 2 := fun t => c11025 h _x10 _x40 t h3 _x37 _x17 h1 _x28 _x13 _x27 _x29
  have h18 : ¬ p false 1 3 := fun t => c94 h h13 h4 _x13 h5 t _x10
  have h19 : ¬ p false 1 2 := fun t => c10466 h _x10 h18 h4 h14 h16 h15 h0 _x17 h5 t _x12 h11
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h22 : ¬ p true 0 1 := fun t => c10969 h _x10 h5 h3 _x40 h19 h2 _x17 h14 t h8 _x28 _x13 _x27 _x29
  have h23 : ¬ p true 1 4 := fun t => c817 h t _x29 h7 h20 h9 h10
  have h24 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h10 t h20 h7
  exact c3404 h _x27 h17 h22 h8 h23 _x40 h24 _x37 h20 h21 _x28
theorem c11029 (_x21 : p false 5 6) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x2 : p false 0 2) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 2 5 := fun t => c394 h _x6 _x1 _x9 _x13 t _x21
  have h3 : ¬ p false 1 6 := fun t => c444 h h1 _x2 _x13 _x9 t _x21
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  exact c3374 h _x33 _x37 h4 _x31 _x39 _x30 _x40 _x41 _x38 _x29 h5 _x36
theorem c11030 (_x23 : p true 0 2) (_x42 : p true 5 6) (_x41 : ¬ p true 4 6) (_x30 : ¬ p true 1 4) (_x31 : p true 1 5) (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x39 : p true 3 6) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : ¬ p true 0 1 := fun t => c293 h _x23 t _x31 _x38 _x39 _x36
  have h1 : ¬ p true 0 3 := fun t => c317 h t _x23 _x28 _x31 _x42 _x39
  exact c1043 h h0 h1 _x26 _x27 _x30 _x37 _x40 _x41
theorem c11031 (_x40 : ¬ p true 4 5) (_x37 : ¬ p true 3 4) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c11023 h t _x17 _x12 _x28 _x13 _x27 _x29)
  have h2 : ¬ p false 3 6 := fun t => c11015 h _x37 t _x17 _x12 _x28 _x13 _x27 _x29
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11027 h t h2 _x37 h1 _x17 h0 _x28 _x13 _x27 _x29)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h12 : ¬ p false 1 5 := fun t => c11028 h t _x40 _x37 _x17 _x12 _x28 _x13 _x27 _x29
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c833 h h13 t h8 h7 h1 h5
  have h15 : ¬ p true 4 6 := fun t => c763 h h13 _x28 h8 t h1 h5
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h17 : ¬ p false 5 6 := fun t => c11029 h t h15 h14 h13 _x40 h3 _x37 h1 h4 h5 h0 h6 h7 _x13 h9 _x29
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h19 : ¬ p true 1 6 := fun t => c3936 h h7 h13 _x28 h18 _x29 h14 _x37 h6 t _x40 h5 h15
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 2 5 := fun t => c424 h h3 h0 h20 h16 h11 t
  have h22 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h23 : ¬ p true 0 2 := fun t => c11030 h t h18 h15 h14 h13 _x40 _x37 h1 h5 h7 _x28 _x27 h10
  have h24 : p true 0 1 := Classical.byContradiction (fun t => c1048 h t h23 h10 _x27 h14 _x37 _x40 h15)
  have h25 : p true 0 3 := Classical.byContradiction (fun t => c1038 h h23 t h10 _x27 h14 _x37 _x40 h15)
  exact c289 h h25 h24 h13 h22 h7 h1
theorem c11032 (_x37 : ¬ p true 3 4) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 6 := Classical.byContradiction (fun t => c11023 h t _x17 _x12 _x28 _x13 _x27 _x29)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p false 3 6 := fun t => c11015 h _x37 t _x17 _x12 _x28 _x13 _x27 _x29
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c11027 h t h6 _x37 h0 _x17 h2 _x28 _x13 _x27 _x29)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11031 h t _x37 _x17 _x12 _x28 _x13 _x27 _x29)
  have h9 : ¬ p true 1 5 := fun t => c819 h t _x29 h0 h3 h4 h8
  have h10 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h4 h8 t h0
  have h11 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  exact c442 h h5 h7 _x13 h1 h11 h12
theorem c11033 (_x21 : p false 5 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 6 := fun t => c492 h _x6 _x5 _x10 _x9 _x13 t
  have h1 : ¬ p false 2 5 := fun t => c394 h _x6 _x1 _x9 _x13 t _x21
  have h2 : ¬ p false 1 2 := fun t => c382 h _x6 _x1 t _x13 _x19 _x21
  have h3 : ¬ p false 3 4 := fun t => c11024 h _x21 h0 _x10 _x19 _x18 t _x9 _x17 _x1 _x13 _x6
  exact c10409 h _x2 _x17 h0 _x21 _x1 h3 _x19 _x9 h2 h1 _x6 _x5
theorem c11034 (_x10 : p false 1 5) (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c11019 h _x19 _x2 _x37 t _x17 _x1 _x28 _x13 _x27 _x29
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c492 h h4 h6 _x10 h1 _x13 t
  have h8 : ¬ p false 5 6 := fun t => c11033 h t _x10 h0 _x19 _x2 h1 _x17 _x1 _x13 h4 h6
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 1 6 := fun t => c755 h t _x28 h3 _x37 h2 h9
  have h11 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h3 t h9 h2
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h11)
  have h14 : ¬ p false 1 2 := fun t => c500 h h4 h6 _x19 _x13 t h12
  have h15 : ¬ p false 2 5 := fun t => c422 h h6 _x1 h12 h13 _x13 t
  have h16 : p false 3 4 := Classical.byContradiction (fun t => c10413 h _x17 h0 _x2 h7 _x10 h13 t _x19 h1 h14 h15 h4 h6)
  exact c10968 h h12 _x10 h16 h0 _x19 h14 h1 _x17 h7 _x13 h4 h6
theorem c11035 (_x19 : p false 4 5) (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 3 6 := fun t => c11019 h _x19 _x2 _x37 t _x17 _x1 _x28 _x13 _x27 _x29
  have h8 : ¬ p false 1 5 := fun t => c11034 h t _x19 _x2 _x37 _x17 _x1 _x28 _x13 _x27 _x29
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c757 h h9 _x28 h3 _x37 _x39 t
  have h11 : ¬ p true 1 6 := fun t => c857 h t h9 h1 _x37 h3 h2
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : ¬ p false 2 6 := fun t => c396 h h6 _x1 h0 _x13 t h12
  have h15 : ¬ p false 2 5 := fun t => c394 h h4 _x1 h0 _x13 t h12
  have h16 : ¬ p false 1 2 := fun t => c382 h h4 _x1 t _x13 _x19 h12
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c7699 h h7 h15 h14 _x2 h16 h13 _x19 h6 t h4 _x17)
  have h18 : p false 3 4 := Classical.byContradiction (fun t => c10409 h _x2 _x17 h14 h12 _x1 t _x19 h0 h16 h15 h4 h6)
  exact c564 h h6 h17 h18 h0 h13 h12
theorem c11036 (_x2 : ¬ p false 0 2) (_x37 : p true 3 4) (_x39 : p true 3 6) (_x17 : ¬ p false 3 5) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p false 4 5 := fun t => c11035 h t _x2 _x37 _x39 _x17 _x1 _x28 _x13 _x27 _x29
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h10 : ¬ p true 1 5 := fun t => c819 h t _x29 _x39 h2 h3 h9
  have h11 : ¬ p true 5 6 := fun t => c761 h _x29 _x28 h3 h9 t _x39
  have h12 : ¬ p true 4 6 := fun t => c785 h _x29 _x28 h2 t h9 h1
  have h13 : ¬ p true 1 6 := fun t => c815 h t _x29 h1 h9 h3 h2
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h10)
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h12)
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h18 : ¬ p false 2 6 := fun t => c492 h h4 h6 h14 h0 _x13 t
  have h19 : ¬ p false 2 5 := fun t => c394 h h4 _x1 h0 _x13 t h15
  have h20 : ¬ p false 1 2 := fun t => c490 h h4 h6 h14 t _x13 h16
  have h21 : p true 2 5 := Classical.byContradiction (fun t => c14 h h19 t)
  have h22 : p false 3 4 := Classical.byContradiction (fun t => c10434 h h15 t _x1 h9 h0 _x39 h20 h19 _x13 h4 _x29)
  have h23 : ¬ p false 1 3 := fun t => c5224 h t h21 h3 h14 h4 h22 h15 _x28 _x29 h7 h1
  have h24 : ¬ p false 3 6 := fun t => c516 h h6 _x1 h0 h22 t h15
  exact c10425 h h17 h23 h18 h24 _x17 h15 h22 h0 h20 h19 _x13 h6
theorem c11037 (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h6 : p true 3 6 := Classical.byContradiction (fun t => c11023 h t _x17 _x12 _x28 _x13 _x27 _x29)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c11032 h t _x17 _x12 _x28 _x13 _x27 _x29)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c11036 h t h7 h6 _x17 h0 _x28 _x13 _x27 _x29)
  have h9 : ¬ p true 1 5 := fun t => c11022 h t h8 h7 h5 h4 h1 _x13 h2 _x29
  have h10 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h9)
  have h11 : ¬ p false 5 6 := fun t => c442 h h3 h8 _x13 h5 h10 t
  have h12 : ¬ p false 4 5 := fun t => c11021 h h10 t h8 h7 h5 h4 _x28 _x13 h2 h3
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  exact c761 h _x29 _x28 h2 h14 h13 h6
theorem c11038 (_x20 : ¬ p false 4 6) (_x2 : ¬ p false 0 2) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x7 : ¬ p false 1 2) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h3 : p false 2 5 := Classical.byContradiction (fun t => c1577 h _x2 _x7 _x12 t _x11 _x18 _x20 _x21)
  have h4 : ¬ p true 0 3 := fun t => c217 h t h0 _x34 h2 h1 _x29
  have h5 : ¬ p false 0 3 := fun t => c48 h t _x1 _x9 _x13 h3 _x17
  exact c3 h h5 h4
theorem c11039 (_x2 : ¬ p false 0 2) (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h5 : ¬ p false 5 6 := fun t => c514 h h0 h1 _x9 h4 h2 t
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 1 6 := fun t => c616 h h0 h9 h2 h4 _x9 t
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 4 5 := fun t => c791 h h11 _x29 h3 h7 t h6
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c518 h h0 h1 _x9 h13 h2 t
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : ¬ p false 1 2 := fun t => c26 h h9 h1 t _x13 h4 h2
  have h17 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h18 : p false 4 6 := Classical.byContradiction (fun t => c11038 h t _x2 h14 h10 h5 h16 _x9 h2 h1 _x12 _x13 h7 _x29)
  have h19 : ¬ p false 1 5 := fun t => c526 h h0 h1 t h2 h4 h18
  have h20 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h21 : ¬ p true 1 4 := fun t => c829 h h20 t h7 h3 h15 h6
  have h22 : ¬ p true 4 6 := fun t => c793 h h20 _x29 h3 h7 t h6
  have h23 : ¬ p true 0 3 := fun t => c317 h t h17 _x28 h20 h6 h15
  have h24 : ¬ p true 0 1 := fun t => c297 h h17 t h20 h6 h15 h3
  exact c1043 h h24 h23 h8 _x27 h21 _x37 h12 h22
theorem c11040 (_x37 : ¬ p true 3 4) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c16 h t _x37)
  have h9 : ¬ p false 5 6 := fun t => c514 h h5 h1 _x9 h8 h0 t
  have h10 : ¬ p false 1 6 := fun t => c616 h h5 h7 h0 h8 _x9 t
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h13 : ¬ p true 4 5 := fun t => c791 h h12 _x29 h2 h4 t h11
  have h14 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h15 : ¬ p false 3 6 := fun t => c518 h h5 h1 _x9 h14 h0 t
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h15 t)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c11039 h t _x37 _x9 _x12 _x28 _x13 _x27 _x29)
  have h18 : ¬ p false 2 5 := fun t => c52 h h17 h1 _x9 h8 h0 t
  have h19 : ¬ p false 1 5 := fun t => c64 h h17 h1 t h0 h8 _x13
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : ¬ p true 4 6 := fun t => c823 h h21 _x29 h16 t h4 h20
  have h23 : ¬ p true 1 4 := fun t => c825 h t _x29 h16 h11 h20 h4
  exact c3142 h h23 h2 h12 h13 h11 h21 h16 h3 h22 h20 _x29
theorem c11041 (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 3 6 := fun t => c518 h h0 h1 _x9 h3 h2 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c11040 h t _x9 _x12 _x28 _x13 _x27 _x29)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c514 h h0 h1 _x9 t h2 _x21
  have h13 : ¬ p false 2 5 := fun t => c394 h h0 h1 _x9 _x13 t _x21
  have h14 : ¬ p false 1 2 := fun t => c382 h h0 h1 t _x13 h3 _x21
  have h15 : p true 2 5 := Classical.byContradiction (fun t => c14 h h13 t)
  have h16 : ¬ p false 4 6 := fun t => c10411 h t h4 h2 _x2 _x15 _x21 h1 h12 _x9 h14 h13 h0 h11
  have h17 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h18 : ¬ p true 0 1 := fun t => c161 h h6 t _x29 h7 h17 h8
  have h19 : ¬ p true 1 5 := fun t => c823 h t _x29 h5 h17 h9 h15
  have h20 : ¬ p true 5 6 := fun t => c777 h _x29 _x28 h15 t h17 h7
  have h21 : ¬ p true 0 4 := fun t => c193 h t h6 _x28 _x29 h5 h17
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  have h23 : ¬ p false 1 3 := fun t => c586 h h0 h22 _x9 t h2 _x21
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c1425 h _x2 h14 h13 _x15 t h23 h12 h4)
  have h25 : ¬ p false 1 6 := fun t => c576 h h22 h24 h2 _x21 t _x9
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c11 h h25 t)
  have h27 : ¬ p true 3 5 := fun t => c767 h h26 _x28 h15 t h7 h17
  exact c3110 h _x27 h18 h21 h26 h20 h27 h19 h9 _x40 h17 _x29
theorem c11042 (_x16 : p false 3 4) (_x21 : ¬ p false 5 6) (_x10 : p false 1 5) (_x18 : ¬ p false 3 6) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 1 2 := fun t => c26 h h3 _x1 t _x13 _x16 _x17
  have h5 : ¬ p false 1 6 := fun t => c616 h h1 h3 _x17 _x16 _x9 t
  have h6 : ¬ p false 4 6 := fun t => c526 h h1 _x1 _x10 _x17 _x16 t
  exact c11038 h h6 _x2 _x18 h5 _x21 h4 _x9 _x17 _x1 _x12 _x13 h0 _x29
theorem c11043 (_x32 : p true 1 6) (_x42 : p true 5 6) (_x10 : p false 1 5) (_x39 : p true 3 6) (_x40 : ¬ p true 4 5) (_x23 : p true 0 2) (_x37 : p true 3 4) (_x1 : p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 1 5 := fun t => c757 h t _x28 h0 _x37 _x39 _x42
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 3 5 := fun t => c755 h _x32 _x28 h0 _x37 t _x42
  have h5 : ¬ p true 2 5 := fun t => c803 h _x32 _x29 _x37 h0 t _x42
  have h6 : ¬ p true 0 1 := fun t => c185 h _x23 t _x32 _x39 _x37 h0
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h5)
  have h8 : ¬ p true 4 6 := fun t => c3892 h h6 h2 h1 _x40 _x37 _x29 h0 h4 _x32 t h5 _x28
  have h9 : ¬ p false 4 6 := fun t => c406 h h3 _x1 _x10 h7 _x13 t
  exact c20 h h9 h8
theorem c11044 (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h4 : ¬ p false 3 6 := fun t => c518 h h0 h1 _x9 h3 h2 t
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c11040 h t _x9 _x12 _x28 _x13 _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 2 6 := fun t => c492 h h0 h9 _x10 _x9 _x13 t
  have h11 : ¬ p false 5 6 := fun t => c11041 h t h10 _x40 _x2 _x9 _x12 _x28 _x13 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p false 3 4 := fun t => c11042 h t h11 _x10 h4 _x2 _x9 h2 h1 _x12 _x13 _x27 _x29
  have h14 : ¬ p true 1 6 := fun t => c11043 h t h12 _x10 h5 _x40 h6 h7 h1 _x28 _x13 _x27 _x29
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 1 2 := fun t => c500 h h0 h9 h3 _x13 t h15
  have h17 : ¬ p false 2 5 := fun t => c496 h h0 h9 t _x13 _x9 h15
  have h18 : ¬ p false 0 3 := fun t => c574 h h0 t h2 h3 _x9 h15
  have h19 : p true 2 5 := Classical.byContradiction (fun t => c14 h h17 t)
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c1425 h _x2 h16 h17 h10 h18 t h13 h4)
  have h21 : ¬ p true 0 4 := fun t => c655 h t h6 h19 h12 h5 h7
  have h22 : ¬ p false 0 4 := fun t => c604 h h0 t h3 h2 h20 h15
  exact c4 h h22 h21
theorem c11045 (_x40 : ¬ p true 4 5) (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c11040 h t _x9 _x12 _x28 _x13 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h8 : ¬ p false 3 6 := fun t => c518 h h4 h2 _x9 h7 h1 t
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c18 h h8 t)
  have h10 : ¬ p false 1 5 := fun t => c11044 h t _x40 _x2 _x9 _x12 _x28 _x13 _x27 _x29
  have h11 : p true 1 5 := Classical.byContradiction (fun t => c10 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c757 h h11 _x28 h3 h0 h9 t
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 2 6 := fun t => c396 h h6 h2 _x9 _x13 t h13
  exact c11041 h h13 h14 _x40 _x2 _x9 _x12 _x28 _x13 _x27 _x29
theorem c11046 (_x2 : ¬ p false 0 2) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c11040 h t _x9 _x12 _x28 _x13 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c11045 h t _x2 _x9 _x12 _x28 _x13 _x27 _x29)
  have h9 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h3 t h8 h0
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c396 h h6 h2 _x9 _x13 t h10
  have h12 : ¬ p false 3 4 := fun t => c514 h h4 h2 _x9 t h1 h10
  have h13 : ¬ p false 2 5 := fun t => c394 h h4 h2 _x9 _x13 t h10
  have h14 : ¬ p false 1 2 := fun t => c10499 h h7 h8 h2 _x9 h12 t _x12 h13 _x13 _x27 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c10302 h _x2 h11 h2 h9 _x9 h10 t h14 _x12 h13 h4 _x29)
  exact c10434 h h10 h12 h2 h8 _x9 h15 h14 h13 _x13 h4 _x29
theorem c11047 (_x21 : p false 5 6) (_x39 : p true 3 6) (_x2 : p false 0 2) (_x37 : p true 3 4) (_x9 : p false 1 4) (_x1 : p false 0 1) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 2 5 := fun t => c394 h _x6 _x1 _x9 _x13 t _x21
  have h1 : ¬ p false 1 5 := fun t => c442 h _x6 _x2 _x13 _x9 t _x21
  have h2 : ¬ p false 1 6 := fun t => c444 h _x5 _x2 _x13 _x9 t _x21
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h0 t)
  have h4 : p true 1 5 := Classical.byContradiction (fun t => c10 h h1 t)
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  exact c853 h h5 h4 h3 _x34 _x37 _x39
theorem c11048 (_x19 : p false 4 5) (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c11046 h t _x9 _x12 _x28 _x13 _x27 _x29)
  have h4 : ¬ p false 1 3 := fun t => c90 h h1 h3 _x13 _x9 t h2
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c11040 h t _x9 _x12 _x28 _x13 _x27 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 3 6 := fun t => c518 h h8 h6 _x9 _x19 h2 t
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : ¬ p false 5 6 := fun t => c11047 h t h10 h3 h5 _x9 h6 _x13 h7 h8 h1
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 1 5 := fun t => c757 h t _x28 h7 h5 h10 h12
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h13)
  have h15 : ¬ p false 2 6 := fun t => c492 h h8 h1 h14 _x9 _x13 t
  have h16 : ¬ p false 3 4 := fun t => c64 h h3 h6 h14 h2 t _x13
  have h17 : ¬ p false 0 3 := fun t => c92 h t h3 _x13 _x9 h14 h2
  have h18 : ¬ p false 1 6 := fun t => c446 h h8 h3 _x13 _x19 h14 t
  have h19 : p false 4 6 := Classical.byContradiction (fun t => c1732 h h17 h4 _x12 h16 h18 h15 t h11)
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : ¬ p false 2 5 := fun t => c450 h h8 h3 t h14 _x9 h19
  have h22 : ¬ p true 2 5 := fun t => c803 h h20 _x29 h5 h7 t h12
  exact c14 h h21 h22
theorem c11049 (_x9 : p false 1 4) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c11040 h t _x9 _x12 _x28 _x13 _x27 _x29)
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c11046 h t _x9 _x12 _x28 _x13 _x27 _x29)
  have h7 : ¬ p false 4 5 := fun t => c11048 h t _x9 _x12 _x28 _x13 _x27 _x29
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h1 t h8 h5
  have h10 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h11 : ¬ p false 2 5 := fun t => c394 h h2 h0 _x9 _x13 t h10
  have h12 : ¬ p false 1 6 := fun t => c444 h h4 h6 _x13 _x9 t h10
  have h13 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h12 t)
  exact c807 h h14 _x29 h5 h8 h13 h1
theorem c11050 (_x10 : p false 1 5) (_x19 : p false 4 5) (_x16 : p false 3 4) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c530 h _x6 _x1 _x10 _x19 _x16 t
  have h1 : ¬ p false 4 6 := fun t => c526 h _x6 _x1 _x10 _x17 _x16 t
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  exact c10793 h _x16 h1 _x10 _x9 h0 _x36 h2 _x1 _x12 _x17 _x13 _x6 _x29
theorem c11051 (_x39 : ¬ p true 3 6) (_x21 : p false 5 6) (_x7 : ¬ p false 1 2) (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c10336 h _x2 _x9 _x21 _x39 _x7 _x12 t _x13 _x27 _x29)
  exact c732 h h0 h2 h4 _x13 _x16 h3
theorem c11052 (_x21 : p false 5 6) (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 1 2 := fun t => c26 h h1 _x1 t _x13 _x16 _x17
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : p true 3 6 := Classical.byContradiction (fun t => c11051 h t _x21 h2 _x16 _x2 _x9 _x12 _x13 _x27 _x29)
  have h9 : ¬ p true 0 4 := fun t => c223 h t h3 _x36 h8 _x29 h4
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c546 h h10 _x1 t _x21 _x17 _x16
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c213 h t h3 h6 h4 h12 h8
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 2 5 := fun t => c682 h h7 h14 _x16 _x13 t _x21
  have h16 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h17 : ¬ p false 4 5 := fun t => c10444 h _x21 h10 h3 t _x16 _x1 _x9 h2 _x12 h15 _x13 h7 _x29
  have h18 : ¬ p true 4 5 := fun t => c843 h h12 h4 t h16 h5 h8
  exact c19 h h17 h18
theorem c11053 (_x16 : p false 3 4) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 2 := fun t => c26 h h5 _x1 t _x13 _x16 _x17
  have h7 : ¬ p false 5 6 := fun t => c11052 h t _x16 _x2 _x9 _x17 _x1 _x12 _x36 _x13 _x27 _x29
  have h8 : p true 5 6 := Classical.byContradiction (fun t => c21 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c801 h h0 _x29 h1 _x36 h8 t
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p false 1 5 := fun t => c11050 h t h10 _x16 _x9 _x17 _x1 _x12 _x36 _x13 h3 _x29
  have h12 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h13 : ¬ p true 3 6 := fun t => c829 h h12 h0 h2 h1 t h8
  have h14 : ¬ p true 4 6 := fun t => c793 h h12 _x29 h1 h2 t h8
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h13)
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c10364 h h9 _x9 h8 h13 h6 _x12 t _x13 _x27 _x29)
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  exact c10772 h h15 _x36 h17 _x1 _x17 h16 _x13 h3 h5
theorem c11054 (_x39 : ¬ p true 3 6) (_x19 : p false 4 5) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : ¬ p false 1 2 := fun t => c382 h h0 h1 t _x13 _x19 _x21
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h5 : ¬ p false 1 4 := fun t => c11049 h t _x12 _x28 _x13 _x27 _x29
  have h6 : ¬ p false 3 4 := fun t => c11053 h t _x2 h5 h4 h1 _x12 h3 _x13 _x27 _x29
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c10336 h _x2 h5 _x21 _x39 h2 _x12 t _x13 _x27 _x29)
  have h12 : ¬ p false 4 6 := fun t => c10772 h h10 h3 t h1 h4 h11 _x13 h0 h9
  have h13 : ¬ p false 0 4 := fun t => c710 h h0 t _x13 h11 h4 h10
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c4 h h13 t)
  have h16 : p false 2 6 := Classical.byContradiction (fun t => c1480 h _x2 h2 _x12 t h13 h5 h6 h12)
  exact c10778 h _x19 h15 _x28 h16 h14 h1 h7 h4 _x13 h0 h9
theorem c11055 (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : ¬ p false 1 4 := fun t => c11049 h t _x12 _x28 _x13 _x27 _x29
  have h4 : ¬ p false 3 4 := fun t => c11053 h t _x2 h3 h2 h1 _x12 h0 _x13 _x27 _x29
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h14 : ¬ p false 1 2 := fun t => c382 h h10 h1 t _x13 h13 _x21
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c11054 h t h13 _x21 _x2 _x12 _x28 _x13 _x27 _x29)
  have h16 : ¬ p true 0 4 := fun t => c223 h t h6 h0 h15 _x29 h7
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c10451 h _x40 h4 h1 h3 h15 h14 _x12 t _x13 _x27 _x29)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h19 : ¬ p false 4 6 := fun t => c10770 h _x28 h15 h4 h3 t h1 _x12 h2 h17 _x13 h10 h12
  have h20 : ¬ p false 1 6 := fun t => c426 h h18 h1 t _x21 h17 _x13
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c4474 h h8 _x29 t h15 h5 h22 h21 h0 h9 h7)
  exact c7060 h _x29 h6 h9 h23 h22 h7 _x28 h15 h21
theorem c11056 (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c10336 h _x2 _x9 _x21 _x39 t _x12 _x14 _x13 _x27 _x29)
  exact c10518 h _x21 _x1 _x9 _x16 h1 _x12 _x14 _x13 h0 _x29
theorem c11057 (_x10 : p false 1 5) (_x14 : p false 2 5) (_x19 : ¬ p false 4 5) (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x36 : p true 2 6) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 2 := fun t => c266 h _x6 _x1 t _x14 _x17 _x18
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c406 h _x6 _x1 _x10 _x14 _x13 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c1477 h _x2 h0 _x12 t _x9 _x16 _x19 h5)
  have h8 : ¬ p true 0 3 := fun t => c225 h t h1 _x36 h6 h2 _x29
  have h9 : ¬ p false 0 3 := fun t => c10918 h _x10 _x18 _x17 _x9 t h0 _x1 _x12 h7 _x13 _x6 h4
  exact c3 h h9 h8
theorem c11058 (_x39 : ¬ p true 3 6) (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c11055 h t _x21 _x2 _x12 _x28 _x13 _x27 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h4 : ¬ p false 1 4 := fun t => c11049 h t _x12 _x28 _x13 _x27 _x29
  have h5 : ¬ p false 3 4 := fun t => c11053 h t _x2 h4 h3 h2 _x12 h1 _x13 _x27 _x29
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h10 : ¬ p false 4 5 := fun t => c11054 h _x39 t _x21 _x2 _x12 _x28 _x13 _x27 _x29
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c11056 h t _x39 _x21 h5 _x2 h4 h2 _x12 _x13 _x27 _x29)
  have h12 : ¬ p false 0 4 := fun t => c710 h h8 t _x13 h11 h3 h9
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p false 1 5 := fun t => c11057 h t h11 h10 h9 h5 _x2 h4 h3 h2 _x12 h1 _x13 h8 _x29
  have h15 : ¬ p true 1 5 := fun t => c85 h h13 h6 h7 _x29 t h0
  exact c10 h h14 h15
theorem c11059 (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : ¬ p false 1 4 := fun t => c11049 h t _x12 _x28 _x13 _x27 _x29
  have h4 : ¬ p false 3 4 := fun t => c11053 h t _x2 h3 h2 h1 _x12 h0 _x13 _x27 _x29
  have h5 : p true 3 4 := Classical.byContradiction (fun t => c16 h h4 t)
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h3 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c11055 h t _x21 _x2 _x12 _x28 _x13 _x27 _x29)
  have h11 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h0 t h10 h5
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c11058 h t _x21 _x2 _x12 _x28 _x13 _x27 _x29)
  have h13 : ¬ p true 0 4 := fun t => c223 h t h6 h0 h12 _x29 h7
  have h14 : ¬ p true 3 5 := fun t => c781 h h7 _x28 h0 h12 t h10
  have h15 : ¬ p true 1 5 := fun t => c819 h t _x29 h12 h0 h9 h10
  have h16 : ¬ p true 2 5 := fun t => c821 h h7 _x29 h12 h0 t h10
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h19 : ¬ p true 1 6 := fun t => c3783 h h15 h14 _x28 h5 h9 h0 h7 h12 h8 t h11 h16
  have h20 : ¬ p false 1 6 := fun t => c426 h h17 h1 t _x21 h18 _x13
  exact c11 h h20 h19
theorem c11060 (_x14 : ¬ p false 2 5) (_x39 : ¬ p true 3 6) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x37 : p true 3 4) (_x9 : ¬ p false 1 4) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c10364 h _x40 _x9 _x42 _x39 t _x12 _x14 _x13 _x27 _x29)
  have h7 : ¬ p true 1 6 := fun t => c803 h t _x29 _x37 h1 h5 _x42
  have h8 : ¬ p false 1 6 := fun t => c500 h h2 h4 h0 _x13 h6 t
  exact c11 h h8 h7
theorem c11061 (_x39 : ¬ p true 3 6) (_x10 : p false 1 5) (_x40 : ¬ p true 4 5) (_x42 : p true 5 6) (_x16 : ¬ p false 3 4) (_x2 : ¬ p false 0 2) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p false 2 6 := fun t => c410 h h1 _x1 _x10 h0 _x13 t
  have h3 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c11060 h t _x39 _x40 _x42 h3 _x9 _x12 _x13 _x27 _x29)
  have h6 : ¬ p false 4 6 := fun t => c406 h h1 _x1 _x10 h5 _x13 t
  have h7 : ¬ p false 1 2 := fun t => c266 h h1 _x1 t h5 _x17 h4
  have h8 : ¬ p false 0 4 := fun t => c710 h h1 t _x13 h5 _x17 h4
  exact c1480 h _x2 h7 _x12 h2 h8 _x9 _x16 h6
theorem c11062 (_x2 : ¬ p false 0 2) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11049 h t _x12 _x28 _x13 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p false 3 4 := fun t => c11053 h t _x2 h0 h2 h3 _x12 h4 _x13 _x27 _x29
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p false 5 6 := fun t => c11059 h t _x2 _x12 _x28 _x13 _x27 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 1 5 := fun t => c805 h t _x29 h9 h5 h4 h11
  have h13 : ¬ p true 4 5 := fun t => c789 h _x29 _x28 h4 h11 t h9
  have h14 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h12)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c11061 h t h14 h13 h11 h8 _x2 h0 h2 h3 _x12 _x13 _x27 _x29)
  have h16 : ¬ p true 0 4 := fun t => c223 h t h7 h4 h15 _x29 h1
  have h17 : ¬ p true 2 5 := fun t => c775 h h1 _x28 t h11 h15 h9
  have h18 : ¬ p true 1 6 := fun t => c11043 h t h11 h14 h15 h13 h7 h9 h3 _x28 _x13 _x27 _x29
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  exact c478 h h6 h19 _x13 h20 h14 h21
theorem c11063 (_x18 : p false 3 6) (_x16 : ¬ p false 3 4) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 4 := Classical.byContradiction (fun t => c16 h _x16 t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11062 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : ¬ p false 1 4 := fun t => c11049 h t _x12 _x28 _x13 _x27 _x29
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c638 h h8 h1 _x13 t h3 _x18
  have h12 : ¬ p false 4 6 := fun t => c642 h h10 h1 _x13 t _x18 h3
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h6 t h13 h0
  have h16 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 h6 h14 h13 t
  have h17 : ¬ p true 1 5 := fun t => c799 h t _x29 h5 h6 h14 h13
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 2 6 := fun t => c292 h h1 h4 h18 h3 _x18 t
  have h20 : ¬ p false 1 2 := fun t => c314 h h8 h1 t h18 h3 _x18
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c1462 h h20 _x12 t h19 h2 _x16 h11 h12)
  have h22 : ¬ p false 1 6 := fun t => c304 h h1 h4 t _x18 h3 h21
  have h23 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  have h24 : ¬ p true 2 5 := fun t => c3381 h h14 h0 h16 _x29 h15 h23 h7 h6 t _x28 h1 h4
  exact c3819 h h6 h16 _x28 h24 h0 h5 h7 _x29 h23 h14 h15
theorem c11064 (_x40 : ¬ p true 4 5) (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c11062 h t _x12 _x28 _x13 _x27 _x29)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h3 : ¬ p false 3 4 := fun t => c634 h h0 h1 _x13 t h2 _x21
  have h4 : ¬ p false 3 6 := fun t => c11063 h t h3 _x12 _x28 _x13 _x27 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : p true 3 4 := Classical.byContradiction (fun t => c16 h h3 t)
  have h7 : ¬ p false 1 4 := fun t => c11049 h t _x12 _x28 _x13 _x27 _x29
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c9 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h16 : ¬ p false 1 2 := fun t => c382 h h0 h9 t _x13 h15 _x21
  have h17 : ¬ p false 1 6 := fun t => c428 h h1 h9 t _x21 h15 _x13
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c10451 h _x40 h3 h9 h7 h5 h16 _x12 t _x13 _x27 _x29)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h17 t)
  have h20 : ¬ p false 2 6 := fun t => c10450 h t h17 h4 h15 h3 h9 h2 h7 h16 _x12 _x13 h0
  have h21 : ¬ p false 4 6 := fun t => c10770 h _x28 h5 h3 h7 t h9 _x12 h2 h18 _x13 h0 h14
  have h22 : ¬ p true 3 5 := fun t => c7894 h h20 h16 h9 h15 h3 h21 _x12 h5 _x28 _x13 _x29 h7 t
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c4474 h h10 _x29 t h5 h6 h19 h23 h11 h12 h8)
  have h25 : p true 5 6 := Classical.byContradiction (fun t => c4035 h h10 h8 _x29 h6 h5 h22 _x28 h11 h19 h23 t)
  exact c777 h _x29 _x28 h24 h25 h23 h6
theorem c11065 (_x21 : p false 5 6) (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11062 h t _x12 _x28 _x13 _x27 _x29)
  have h1 : ¬ p false 1 4 := fun t => c11049 h t _x12 _x28 _x13 _x27 _x29
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c9 h h1 t)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 3 4 := fun t => c634 h h8 h0 _x13 t h3 _x21
  have h10 : p true 3 4 := Classical.byContradiction (fun t => c16 h h9 t)
  have h11 : ¬ p false 3 6 := fun t => c11063 h t h9 _x12 _x28 _x13 _x27 _x29
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c11064 h t _x21 _x12 _x28 _x13 _x27 _x29)
  have h14 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h6 t h13 h10
  have h15 : ¬ p true 3 5 := fun t => c781 h h2 _x28 h6 h12 t h13
  have h16 : ¬ p true 1 5 := fun t => c819 h t _x29 h12 h6 h7 h13
  have h17 : ¬ p true 2 5 := fun t => c821 h h2 _x29 h12 h6 t h13
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h20 : ¬ p true 1 6 := fun t => c3783 h h16 h15 _x28 h10 h7 h6 h2 h12 h5 t h14 h17
  have h21 : ¬ p false 4 6 := fun t => c416 h h0 h4 h18 _x21 t _x13
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c20 h h21 t)
  have h24 : ¬ p false 0 4 := fun t => c478 h h8 t _x13 h19 h18 h22
  have h25 : p true 0 4 := Classical.byContradiction (fun t => c4 h h24 t)
  have h26 : ¬ p true 0 1 := fun t => c163 h h25 t _x29 h12 h6 h7
  have h27 : ¬ p true 0 3 := fun t => c249 h h25 t h12 h6 _x28 h2
  have h28 : ¬ p true 0 2 := fun t => c193 h h25 t _x28 _x29 h12 h23
  exact c1105 h h26 h28 h27 _x27 h16 h17 h15 h14
theorem c11066 (_x12 : ¬ p false 2 3) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c11013 h t _x12 _x28 _x13 _x27 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11037 h t _x12 _x28 _x13 _x27 _x29)
  have h8 : ¬ p false 1 4 := fun t => c11049 h t _x12 _x28 _x13 _x27 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c11062 h t _x12 _x28 _x13 _x27 _x29)
  have h11 : ¬ p false 5 6 := fun t => c11065 h t _x12 _x28 _x13 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 4 5 := fun t => c801 h h9 _x29 h5 h0 h12 t
  have h14 : ¬ p true 3 5 := fun t => c817 h h9 _x29 t h12 h0 h1
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  have h16 : ¬ p false 3 6 := fun t => c638 h h2 h10 _x13 h15 h7 t
  have h17 : p true 3 6 := Classical.byContradiction (fun t => c18 h h16 t)
  have h18 : ¬ p true 1 5 := fun t => c829 h t h9 h1 h5 h17 h12
  have h19 : ¬ p true 2 5 := fun t => c825 h h9 _x29 h17 h12 t h1
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h22 : ¬ p true 4 6 := fun t => c3866 h h13 h18 _x28 h5 h1 h9 h0 _x29 h14 h17 t h19
  have h23 : ¬ p false 3 4 := fun t => c64 h h10 h6 h20 h7 t _x13
  have h24 : ¬ p false 4 6 := fun t => c10770 h _x28 h17 h23 h8 t h6 _x12 h7 h21 _x13 h2 h4
  exact c20 h h24 h22
theorem c11067 (_x23 : p true 0 2) (_x22 : p true 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 3 5 := fun t => c5792 h h0 _x29 t _x23
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 4 6 := fun t => c734 h h3 h5 h7 h0 _x13 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h10 : ¬ p true 3 4 := fun t => c161 h _x23 _x22 _x29 t h9 h1
  have h11 : ¬ p true 3 6 := fun t => c165 h _x23 _x22 _x29 t h9 h2
  have h12 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h10)
  have h13 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h11)
  have h14 : ¬ p false 4 5 := fun t => c738 h h3 h5 t _x13 h0 h13
  have h15 : ¬ p false 2 5 := fun t => c732 h h3 h5 t _x13 h12 h13
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  have h18 : ¬ p false 1 4 := fun t => c10535 h _x23 h12 h16 _x22 t h0 h17 _x13 h3 _x29
  have h19 : ¬ p true 1 5 := fun t => c413 h _x23 _x22 t h16 h9 h1
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h22 : ¬ p true 5 6 := fun t => c401 h _x23 _x22 h20 h16 t h1
  have h23 : ¬ p false 1 2 := fun t => c370 h h3 h5 h21 t h0 h13
  have h24 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h22)
  exact c10550 h h12 h24 h18 h23 h0 h15 _x13 h3 _x29
theorem c11068 (_x17 : ¬ p false 3 5) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h8 : ¬ p false 1 5 := fun t => c442 h h3 _x2 _x13 h7 t _x21
  have h9 : ¬ p false 1 6 := fun t => c444 h h5 _x2 _x13 h7 t _x21
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h12 : ¬ p true 3 4 := fun t => c11022 h h10 _x2 t h7 h6 h1 _x13 h2 _x29
  have h13 : ¬ p true 4 5 := fun t => c815 h h11 _x29 h6 t h2 h1
  have h14 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h12)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h13)
  exact c622 h h3 _x2 h0 h14 h15 _x21
theorem c11070 (_x35 : p true 2 5) (_x40 : p true 4 5) (_x18 : p false 3 6) (_x37 : p true 3 4) (_x41 : p true 4 6) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x36 : p true 2 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 1 6 := fun t => c807 h t _x29 _x37 _x40 _x35 _x36
  have h3 : ¬ p true 1 5 := fun t => c809 h t _x29 _x37 _x41 _x36 _x35
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h2)
  have h5 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h3)
  exact c328 h h1 _x2 _x12 _x18 h4 h5
theorem c11071 (_x21 : p false 5 6) (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 2 := fun t => c11067 h t h0 _x28 _x13 _x27 _x29
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c11068 h t _x21 h2 _x28 _x13 _x27 _x29)
  have h10 : ¬ p false 4 6 := fun t => c734 h h6 h8 h9 h3 _x13 t
  have h11 : ¬ p false 0 4 := fun t => c706 h h6 t _x13 h3 h9 _x21
  have h12 : ¬ p false 3 4 := fun t => c634 h h6 h2 _x13 t h9 _x21
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h14 : p true 0 4 := Classical.byContradiction (fun t => c4 h h11 t)
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h16 : ¬ p true 0 3 := fun t => c153 h t h0 _x28 h4 h13 h15
  have h17 : ¬ p true 3 6 := fun t => c163 h h14 h0 _x29 t h4 h5
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h16)
  have h19 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h17)
  have h20 : ¬ p false 4 5 := fun t => c670 h h6 h18 h3 _x13 t _x21
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c19 h h20 t)
  have h22 : ¬ p true 2 5 := fun t => c11070 h t h21 h19 h15 h13 h2 h3 h4 _x29
  have h23 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h22)
  have h24 : ¬ p false 1 2 := fun t => c10852 h h19 t h8 h2 h12 _x1 h9 h23 _x13 h6
  exact c10843 h _x21 h11 h18 h4 h24 _x28 _x1 h10 h3 h23 _x13 h6 _x29
theorem c11072 (_x17 : ¬ p false 3 5) (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c11071 h t _x1 _x28 _x13 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 2 := fun t => c11067 h t h2 _x28 _x13 _x27 _x29
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h5 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h11 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h6 t h1 h9
  have h12 : ¬ p true 1 4 := fun t => c817 h t _x29 h9 h1 h5 h6
  have h13 : ¬ p true 0 3 := fun t => c273 h t h2 _x28 h5 h1 h9
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 1 6 := fun t => c238 h h7 h14 h4 _x13 h10 t
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h15 t)
  have h17 : ¬ p true 4 5 := fun t => c815 h h16 _x29 h9 t h6 h5
  have h18 : ¬ p true 3 4 := fun t => c755 h h16 _x28 h6 t h9 h1
  exact c1038 h h3 h13 h8 _x27 h12 h18 h17 h11
theorem c11073 (_x9 : p false 1 4) (_x15 : ¬ p false 2 6) (_x4 : p false 0 4) (_x18 : ¬ p false 3 6) (_x20 : ¬ p false 4 6) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x2 : p false 0 2) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 3 := fun t => c90 h _x5 _x2 _x13 _x9 t _x17
  have h1 : ¬ p false 1 2 := fun t => c130 h _x5 _x4 _x9 t _x12 _x17
  have h2 : ¬ p false 1 5 := fun t => c88 h _x4 _x2 _x12 _x17 t _x9
  exact c1377 h _x1 h1 h0 h2 _x15 _x18 _x20 _x21
theorem c11074 (_x14 : p false 2 5) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x29 : p true 1 3) (_x1 : ¬ p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 2 := Classical.byContradiction (fun t => c10841 h _x4 _x36 t _x28 _x9 _x1 _x12 _x17 _x14 _x13 _x6 _x29)
  exact c10849 h _x4 _x36 h0 _x28 _x9 _x1 _x12 _x17 _x14 _x13 _x6 _x29
theorem c11075 (_x18 : ¬ p false 3 6) (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11072 h t _x1 _x28 _x13 _x27 _x29)
  have h5 : ¬ p false 4 6 := fun t => c734 h h0 h2 h4 h3 _x13 t
  have h6 : ¬ p false 5 6 := fun t => c11071 h t _x1 _x28 _x13 _x27 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h9 : ¬ p true 0 2 := fun t => c11067 h t h8 _x28 _x13 _x27 _x29
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c18 h _x18 t)
  have h14 : ¬ p true 0 4 := fun t => c163 h t h8 _x29 h13 h11 h12
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c10840 h t h15 h11 _x28 h3 h4 _x13 h0 _x29
  have h17 : ¬ p false 1 4 := fun t => c11073 h t h16 h15 _x18 h5 h4 h6 h10 _x1 h3 _x13 h2
  have h18 : p true 1 4 := Classical.byContradiction (fun t => c9 h h17 t)
  have h19 : ¬ p true 2 5 := fun t => c825 h h18 _x29 h13 h7 t h12
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  exact c11074 h h20 h15 h11 _x28 _x29 _x1 h3 h4 h17 _x13 h0
theorem c11076 (_x1 : ¬ p false 0 1) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h7 : ¬ p true 0 2 := fun t => c11067 h t h6 _x28 _x13 _x27 _x29
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c11071 h t _x1 _x28 _x13 _x27 _x29
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c11072 h t _x1 _x28 _x13 _x27 _x29)
  have h12 : ¬ p false 4 6 := fun t => c734 h h3 h5 h11 h0 _x13 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c765 h _x29 _x28 h2 h13 h10 t
  have h15 : p false 3 6 := Classical.byContradiction (fun t => c11075 h t _x1 _x28 _x13 _x27 _x29)
  have h16 : ¬ p false 4 5 := fun t => c738 h h3 h5 t _x13 h0 h15
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 3 4 := fun t => c789 h _x29 _x28 h1 h10 h17 t
  have h19 : ¬ p true 3 6 := fun t => c761 h _x29 _x28 h2 h17 h10 t
  have h20 : ¬ p true 0 4 := fun t => c393 h t h6 _x28 h1 h10 h17
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h18)
  have h22 : p true 2 3 := Classical.byContradiction (fun t => c987 h h7 h20 h4 _x27 t h18 h14 h19)
  have h23 : ¬ p true 1 5 := fun t => c799 h t _x29 h22 h1 h13 h17
  have h24 : ¬ p true 1 4 := fun t => c801 h t _x29 h22 h1 h10 h17
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h23)
  have h26 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h24)
  exact c86 h h5 h8 h0 h21 h26 h25
theorem c11077 (_x37 : ¬ p true 3 4) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x41 : ¬ p true 4 6) (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x38 : p true 3 5) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x27 : ¬ p true 0 6) (_x26 : ¬ p true 0 5) : False := by
  have h0 : p true 0 3 := Classical.byContradiction (fun t => c1038 h _x23 t _x26 _x27 _x30 _x37 _x40 _x41)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1048 h t _x23 _x26 _x27 _x30 _x37 _x40 _x41)
  exact c273 h h0 h1 _x28 _x36 _x42 _x38
theorem c11078 (_x17 : ¬ p false 3 5) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11076 h t _x28 _x13 _x27 _x29)
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c7932 h _x28 _x29 t _x17)
  have h8 : ¬ p true 0 2 := fun t => c5792 h h1 _x29 h6 t
  have h9 : ¬ p false 3 6 := fun t => c166 h h4 h0 h7 _x13 h1 t
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h12 : ¬ p false 5 6 := fun t => c11068 h _x17 t h10 _x28 _x13 _x27 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 4 6 := fun t => c765 h _x29 _x28 h3 t h13 h6
  have h15 : ¬ p true 1 4 := fun t => c817 h t _x29 h6 h13 h2 h3
  have h16 : ¬ p true 4 5 := fun t => c761 h _x29 _x28 h3 t h13 h11
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c11077 h t h16 h15 h14 h13 h8 h6 h2 _x28 _x27 h5)
  have h19 : ¬ p true 1 5 := fun t => c805 h t _x29 h18 h3 h2 h13
  have h20 : ¬ p false 1 5 := fun t => c11021 h t h17 h10 h18 h7 h6 _x28 _x13 h3 h4
  exact c10 h h20 h19
theorem c11079 (_x16 : p false 3 4) (_x18 : p false 3 6) (_x7 : ¬ p false 1 2) (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 2 5 := fun t => c732 h _x6 h1 t _x13 _x16 _x18
  exact c10550 h _x16 _x21 _x9 _x7 _x12 h2 _x13 _x6 _x29
theorem c11080 (_x21 : p false 5 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x36 : p true 2 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 4 6 := fun t => c734 h _x6 h2 _x17 _x12 _x13 t
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : ¬ p false 1 4 := fun t => c46 h h2 _x1 t _x13 _x12 _x17
  have h6 : ¬ p false 1 2 := fun t => c262 h _x6 _x1 t _x12 _x17 _x21
  have h7 : ¬ p false 0 4 := fun t => c706 h _x6 t _x13 _x12 _x17 _x21
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  have h9 : ¬ p true 3 6 := fun t => c193 h h8 h0 _x28 _x29 t h4
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t h9)
  have h11 : ¬ p false 3 4 := fun t => c11079 h t h10 h6 _x21 h5 _x12 _x13 _x6 _x29
  have h12 : p true 3 4 := Classical.byContradiction (fun t => c16 h h11 t)
  have h13 : ¬ p false 2 5 := fun t => c10877 h h10 h11 h6 h7 _x36 _x28 _x1 h3 _x12 t _x13 _x6 _x29
  have h14 : ¬ p true 1 6 := fun t => c219 h h8 h0 _x36 t _x29 h12
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c1475 h _x2 h6 h13 t h7 h5 h11 h3)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  exact c298 h h2 _x1 h16 h15 _x12 _x17
theorem c11081 (_x39 : ¬ p true 3 6) (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c11076 h t _x28 _x13 _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11078 h t _x28 _x13 _x27 _x29)
  have h5 : ¬ p false 5 6 := fun t => c11080 h t _x2 h4 h3 h2 h1 _x28 _x13 h0 _x29
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h8 : ¬ p true 0 1 := fun t => c11067 h h7 t _x28 _x13 _x27 _x29
  have h9 : ¬ p true 3 5 := fun t => c5792 h h2 _x29 t h7
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 1 4 := fun t => c46 h h11 h3 t _x13 h2 h4
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p false 4 6 := fun t => c734 h h0 h11 h4 h2 _x13 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h14 t)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h17 : ¬ p false 4 5 := fun t => c738 h h0 h11 t _x13 h2 h16
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c789 h _x29 _x28 h1 h6 h18 t
  have h20 : ¬ p true 2 3 := fun t => c801 h h13 _x29 t h1 h6 h18
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c992 h h8 t h10 _x27 h20 h19 h9 _x39)
  have h23 : ¬ p false 1 2 := fun t => c26 h h11 h3 t _x13 h21 h4
  have h24 : ¬ p false 2 6 := fun t => c736 h h0 h11 h4 h21 _x13 t
  have h25 : ¬ p false 2 5 := fun t => c732 h h0 h11 t _x13 h21 h16
  have h26 : ¬ p true 1 5 := fun t => c437 h h22 h7 _x28 t h6 h15
  have h27 : p false 0 4 := Classical.byContradiction (fun t => c1474 h _x2 h23 h25 h24 t h12 h17 h14)
  have h28 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h26)
  exact c62 h h27 h3 h28 h4 h2 _x13
theorem c11082 (_x2 : ¬ p false 0 2) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11076 h t _x28 _x13 _x27 _x29)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11078 h t _x28 _x13 _x27 _x29)
  have h5 : ¬ p false 1 4 := fun t => c46 h h1 h2 t _x13 h3 h4
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c9 h h5 t)
  have h7 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h11 : ¬ p false 5 6 := fun t => c11080 h t _x2 h4 h2 h3 h7 _x28 _x13 h9 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c11081 h t _x2 _x28 _x13 _x27 _x29)
  have h14 : ¬ p true 0 4 := fun t => c223 h t h10 h7 h13 _x29 h6
  have h15 : ¬ p true 2 5 := fun t => c825 h h6 _x29 h13 h12 t h8
  have h16 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h14)
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  exact c10874 h h16 h7 _x28 h2 h3 h4 h17 _x13 h9 _x29
theorem c11083 (_x21 : p false 5 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c11082 h t _x28 _x13 _x27 _x29)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c11076 h t _x28 _x13 _x27 _x29)
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11078 h t _x28 _x13 _x27 _x29)
  have h6 : ¬ p false 1 4 := fun t => c46 h h2 h3 t _x13 h4 h5
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c9 h h6 t)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p false 4 6 := fun t => c734 h h8 h2 h5 h4 _x13 t
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h9 t)
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h12 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h13 : ¬ p false 1 2 := fun t => c262 h h8 h3 t h4 h5 _x21
  have h14 : ¬ p false 0 4 := fun t => c706 h h8 t _x13 h4 h5 _x21
  have h15 : ¬ p false 3 4 := fun t => c634 h h8 h0 _x13 t h5 _x21
  have h16 : ¬ p false 1 6 := fun t => c308 h h0 h3 t _x21 h5 h4
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h18 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h20 : ¬ p true 0 3 := fun t => c229 h h17 t _x29 _x28 h11 h10
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 4 5 := fun t => c670 h h8 h21 h4 _x13 t _x21
  have h23 : p true 4 5 := Classical.byContradiction (fun t => c19 h h22 t)
  have h24 : ¬ p true 3 5 := fun t => c785 h _x29 _x28 h11 h10 h23 t
  have h25 : ¬ p true 5 6 := fun t => c789 h _x29 _x28 h11 t h23 h18
  have h26 : ¬ p true 2 5 := fun t => c807 h h19 _x29 h18 h23 t h11
  have h27 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h26)
  have h28 : ¬ p true 3 6 := fun t => c3845 h h11 h12 _x28 h26 h24 t h18 h7 _x29 h19 h10 h25
  have h29 : ¬ p false 3 6 := fun t => c10877 h t h15 h13 h14 h11 _x28 h3 h9 h4 h27 _x13 h8 _x29
  exact c18 h h29 h28
theorem c11084 (_x39 : ¬ p true 3 6) (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11078 h t _x28 _x13 _x27 _x29)
  have h5 : ¬ p false 4 6 := fun t => c734 h h0 h2 h4 h3 _x13 t
  have h6 : p true 4 6 := Classical.byContradiction (fun t => c20 h h5 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p false 5 6 := fun t => c11083 h t _x28 _x13 _x27 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p true 3 5 := fun t => c765 h _x29 _x28 h7 h6 h9 t
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c11082 h t _x28 _x13 _x27 _x29)
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c11076 h t _x28 _x13 _x27 _x29)
  have h13 : ¬ p false 1 4 := fun t => c46 h h2 h12 t _x13 h3 h4
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h16 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h17 : ¬ p false 4 5 := fun t => c738 h h0 h2 t _x13 h3 h16
  have h18 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h19 : ¬ p true 3 4 := fun t => c789 h _x29 _x28 h15 h9 h18 t
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h19)
  have h21 : ¬ p false 1 5 := fun t => c64 h h11 h12 t h4 h20 _x13
  have h22 : ¬ p false 1 6 := fun t => c184 h h11 h12 t h16 h20 _x13
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  have h24 : p true 1 6 := Classical.byContradiction (fun t => c11 h h22 t)
  exact c3929 h h23 h15 _x28 h18 h7 _x39 h14 h10 h24 h6 h9
theorem c11085 (_x28 : p true 1 2) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c10944 h t _x28 _x13 _x27 _x29)
  have h5 : p false 2 3 := Classical.byContradiction (fun t => c11066 h t _x28 _x13 _x27 _x29)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c11076 h t _x28 _x13 _x27 _x29)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c11078 h t _x28 _x13 _x27 _x29)
  have h8 : ¬ p false 4 6 := fun t => c734 h h1 h3 h7 h5 _x13 t
  have h9 : ¬ p false 1 4 := fun t => c46 h h3 h6 t _x13 h5 h7
  have h10 : p true 4 6 := Classical.byContradiction (fun t => c20 h h8 t)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h9 t)
  have h12 : ¬ p false 5 6 := fun t => c11083 h t _x28 _x13 _x27 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : p true 3 6 := Classical.byContradiction (fun t => c11084 h t _x28 _x13 _x27 _x29)
  have h15 : ¬ p true 2 5 := fun t => c825 h h11 _x29 h14 h13 t h0
  have h16 : ¬ p true 4 5 := fun t => c761 h _x29 _x28 h0 t h13 h14
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h15)
  have h18 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h19 : ¬ p false 0 4 := fun t => c10874 h t h4 _x28 h6 h5 h7 h17 _x13 h1 _x29
  have h20 : ¬ p false 3 6 := fun t => c738 h h1 h3 h18 _x13 h5 t
  have h21 : ¬ p false 1 3 := fun t => c34 h h3 h6 t h5 _x13 h18
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : ¬ p true 0 3 := fun t => c229 h h22 t _x29 _x28 h4 h10
  have h24 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h23)
  have h25 : ¬ p false 1 5 := fun t => c66 h h24 h6 t h18 _x13 h5
  have h26 : ¬ p false 1 2 := fun t => c28 h h24 h6 t _x13 h18 h7
  have h27 : ¬ p false 2 6 := fun t => c694 h h1 h24 h7 h18 _x13 t
  exact c1362 h h26 h21 h9 h25 h27 h20 h8 h12
theorem c11086 (_x23 : p true 0 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h2 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 4 5 := fun t => c45 h _x23 _x22 _x29 _x38 t h4
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c498 h h5 h7 h9 t h3 h1
  have h11 : ¬ p false 1 6 := fun t => c500 h h5 h7 h9 _x13 h3 t
  have h12 : ¬ p false 0 3 := fun t => c698 h h7 t h0 h1 _x13 h9
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h16 : ¬ p true 4 6 := fun t => c187 h h15 _x22 h14 t h4 _x33
  have h17 : ¬ p true 2 5 := fun t => c49 h h15 _x22 h13 h4 t _x38
  have h18 : ¬ p true 1 5 := fun t => c93 h h15 _x23 h4 h13 t _x38
  exact c1903 h h6 h18 h17 h8 _x27 _x36 _x39 h16
theorem c11087 (_x19 : p false 4 5) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 1 4 := fun t => c498 h _x6 _x5 _x19 t _x7 _x15
  have h3 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 _x19 _x13 _x7 t
  have h4 : ¬ p false 0 3 := fun t => c698 h _x5 t _x18 _x15 _x13 _x19
  have h5 : p true 1 6 := Classical.byContradiction (fun t => c11 h h3 t)
  have h6 : p false 1 5 := Classical.byContradiction (fun t => c1221 h _x1 h2 t h3 h4 _x12 _x16 _x17)
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h8 : ¬ p false 4 6 := fun t => c434 h _x6 _x2 _x7 h6 _x19 t
  have h9 : ¬ p true 4 6 := fun t => c187 h h7 h0 h5 t _x34 h1
  exact c20 h h8 h9
theorem c11088 (_x9 : p false 1 4) (_x19 : ¬ p false 4 5) (_x16 : ¬ p false 3 4) (_x8 : ¬ p false 1 3) (_x21 : p false 5 6) (_x2 : p false 0 2) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 1 5 := fun t => c492 h _x6 _x5 t _x9 _x13 _x15
  have h1 : ¬ p false 1 6 := fun t => c444 h _x5 _x2 _x13 _x9 t _x21
  have h2 : ¬ p false 0 4 := fun t => c468 h _x5 t _x9 _x7 _x15 _x21
  have h3 : ¬ p false 4 6 := fun t => c432 h _x5 _x2 _x7 _x9 t _x21
  exact c1268 h _x1 _x8 h0 h1 h2 _x16 _x19 h3
theorem c11089 (_x31 : p true 1 5) (_x30 : p true 1 4) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x21 : p false 5 6) (_x18 : p false 3 6) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 4 := fun t => c63 h t _x22 _x31 _x38 _x33 _x34
  have h1 : ¬ p true 0 3 := fun t => c67 h t _x22 _x31 _x40 _x34 _x33
  have h2 : ¬ p true 2 5 := fun t => c7307 h _x33 _x37 t _x38 _x29 _x40 _x34 _x30 _x36 _x31
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h2)
  exact c704 h h3 h4 _x18 _x21 h5 _x13
theorem c11090 (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : ¬ p true 0 2 := fun t => c11086 h t _x39 _x36 h2 h1 h0 _x13 _x27 _x29
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 3 := fun t => c312 h h12 h4 h8 t h5 _x21
  have h14 : ¬ p false 3 4 := fun t => c636 h h12 h4 _x13 t h5 _x21
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p false 4 5 := fun t => c11087 h t h14 h4 h5 h6 _x1 _x17 _x12 h8 _x13 h9 h10 h12
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p false 1 4 := fun t => c11088 h t h16 h14 h13 _x21 h4 h6 _x1 h8 _x13 h10 h12
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 1 5 := fun t => c11089 h t h19 h17 h15 _x21 h5 _x36 h2 h1 h0 _x13 h9 _x29
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h22 : ¬ p false 0 4 := fun t => c8501 h _x21 _x17 h10 t h4 _x13 h21 _x29
  have h23 : ¬ p false 4 6 := fun t => c490 h h10 h12 h21 h8 _x13 t
  exact c10513 h _x17 h21 h12 h4 h22 h23 _x21 h16 h6 h18 h8 _x12
theorem c11091 (_x9 : p false 1 4) (_x42 : p true 5 6) (_x2 : p false 0 2) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x22 : p true 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 3 4 := fun t => c194 h h4 _x2 h2 _x9 t _x18
  have h8 : ¬ p false 1 5 := fun t => c492 h h4 h6 t _x9 _x13 _x15
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c10485 h _x15 _x22 _x9 h7 h2 _x12 t _x13 h4 _x29)
  have h10 : p true 1 5 := Classical.byContradiction (fun t => c10 h h8 t)
  have h11 : ¬ p false 4 6 := fun t => c494 h h4 h6 h9 h2 _x9 t
  have h12 : ¬ p true 4 6 := fun t => c793 h h10 _x29 h0 h3 t _x42
  exact c20 h h11 h12
theorem c11092 (_x16 : p false 3 4) (_x11 : p false 1 6) (_x2 : p false 0 2) (_x18 : p false 3 6) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 2 5 := fun t => c732 h h3 h5 t _x13 _x16 _x18
  have h7 : ¬ p false 0 4 := fun t => c198 h t _x2 h1 _x11 _x18 _x16
  have h8 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c4 h h7 t)
  exact c43 h h9 _x22 _x29 _x38 h8 h2
theorem c11093 (_x35 : p true 2 5) (_x40 : p true 4 5) (_x30 : p true 1 4) (_x42 : p true 5 6) (_x23 : ¬ p true 0 2) (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 6 := fun t => c827 h t _x30 _x34 _x33 _x38 _x42
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : ¬ p true 0 4 := fun t => c43 h t _x22 _x29 _x38 _x35 _x34
  have h3 : ¬ p true 4 6 := fun t => c797 h _x30 _x29 _x33 _x35 _x42 t
  have h4 : ¬ p true 0 3 := fun t => c55 h t _x22 _x30 _x40 _x35 _x33
  exact c1141 h _x23 h4 h2 h1 h0 _x36 _x39 h3
theorem c11094 (_x39 : ¬ p true 3 6) (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h11 : ¬ p true 0 2 := fun t => c11086 h t _x39 _x36 h1 h2 h3 _x13 _x27 _x29
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 5 6 := fun t => c11090 h t _x39 _x36 _x1 _x17 _x12 _x13 _x27 _x29
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c21 h h13 t)
  have h15 : ¬ p false 1 4 := fun t => c11091 h t h14 h12 h10 h0 h1 _x12 _x13 _x27 _x29
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : ¬ p true 1 6 := fun t => c827 h t h16 h6 h3 h2 h14
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h17)
  have h19 : ¬ p false 4 5 := fun t => c500 h h7 h9 t _x13 h5 h18
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c19 h h19 t)
  have h21 : ¬ p true 2 5 := fun t => c11093 h t h20 h16 h14 h11 _x39 _x36 h1 h2 h3 h6 _x29
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h23 : ¬ p false 0 3 := fun t => c366 h h9 t h10 h18 h5 h22
  have h24 : p true 0 3 := Classical.byContradiction (fun t => c3 h h23 t)
  have h25 : ¬ p true 1 5 := fun t => c67 h h24 h1 t h20 h6 h3
  have h26 : ¬ p true 4 6 := fun t => c525 h h24 h1 h16 t h14 h2
  have h27 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h25)
  have h28 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h26)
  exact c490 h h7 h9 h27 h5 _x13 h28
theorem c11095 (_x36 : ¬ p true 2 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11094 h t _x36 _x1 _x17 _x12 _x13 _x27 _x29)
  have h10 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h6 h9 _x29 t _x17)
  have h11 : ¬ p false 1 5 := fun t => c492 h h5 h7 t h10 _x13 h8
  have h12 : ¬ p false 4 5 := fun t => c498 h h5 h7 t h10 h3 h8
  have h13 : p true 1 5 := Classical.byContradiction (fun t => c10 h h11 t)
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h15 : ¬ p true 0 3 := fun t => c67 h t h0 h13 h14 h4 h1
  have h16 : ¬ p true 1 6 := fun t => c859 h t h13 h14 h4 h1 h9
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h15)
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h19 : ¬ p false 3 4 := fun t => c244 h h5 h17 t _x13 h3 h18
  have h20 : ¬ p false 2 5 := fun t => c496 h h5 h7 t _x13 h10 h18
  exact c10485 h h8 h0 h10 h19 h3 _x12 h20 _x13 h5 _x29
theorem c11096 (_x9 : p false 1 4) (_x23 : p true 0 2) (_x18 : p false 3 6) (_x36 : p true 2 6) (_x1 : ¬ p false 0 1) (_x38 : p true 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : ¬ p true 4 5 := fun t => c45 h _x23 h5 _x29 _x38 t h6
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 1 6 := fun t => c500 h h4 h1 h8 _x13 h3 t
  have h10 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  have h11 : ¬ p true 5 6 := fun t => c281 h _x23 h5 _x29 _x38 t _x36
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 3 4 := fun t => c10961 h t h3 h8 _x18 _x9 _x1 _x12 _x13 h4 h1
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h15 : ¬ p true 1 5 := fun t => c65 h _x23 h5 t _x38 h14 h6
  have h16 : ¬ p true 0 4 := fun t => c219 h t _x23 _x36 h10 _x29 h14
  have h17 : ¬ p true 0 3 := fun t => c181 h t h5 h10 _x36 h6 h14
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h15)
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h16)
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  exact c584 h h19 h20 _x18 h12 h18 _x9
theorem c11097 (_x23 : p true 0 2) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11095 h t _x1 _x17 _x12 _x13 _x27 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 5 6 := fun t => c281 h _x23 h1 _x29 h2 t h0
  have h10 : ¬ p true 4 5 := fun t => c45 h _x23 h1 _x29 h2 t h5
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h10)
  have h13 : ¬ p false 1 6 := fun t => c500 h h6 h8 h12 _x13 h4 t
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h15 : ¬ p false 1 4 := fun t => c11096 h t _x23 _x18 h0 _x1 h2 _x12 _x13 _x27 _x29
  have h16 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c7553 h t h1 h9 _x23 h5 _x29 h15 _x17)
  have h18 : ¬ p true 0 3 := fun t => c233 h h17 t _x29 h14 h0 h5
  have h19 : ¬ p true 2 5 := fun t => c103 h h17 _x23 t h2 _x29 h16
  have h20 : ¬ p true 3 4 := fun t => c219 h h17 _x23 h0 h14 _x29 t
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h19)
  have h23 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h20)
  exact c682 h h6 h21 h23 _x13 h22 h11
theorem c11098 (_x9 : p false 1 4) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c11097 h t _x18 _x1 _x17 _x12 _x13 _x27 _x29
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c11095 h t _x1 _x17 _x12 _x13 _x27 _x29)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 3 := fun t => c210 h h8 h1 _x13 _x9 t _x18
  have h12 : ¬ p false 3 4 := fun t => c194 h h8 h1 h6 _x9 t _x18
  have h13 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c11022 h t h1 h13 _x9 h4 h2 _x13 h7 _x29
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 2 6 := fun t => c492 h h8 h10 h15 _x9 _x13 t
  have h17 : ¬ p false 5 6 := fun t => c442 h h8 h1 _x13 _x9 h15 t
  have h18 : ¬ p false 4 6 := fun t => c490 h h8 h10 h15 h6 _x13 t
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h18 t)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c1712 h h11 _x12 h12 _x17 t h16 h18 h17)
  have h22 : ¬ p true 1 4 := fun t => c817 h t _x29 h4 h19 h2 h7
  have h23 : ¬ p true 0 4 := fun t => c509 h t h3 _x29 h4 h19 h20
  have h24 : ¬ p false 4 5 := fun t => c500 h h8 h10 t _x13 h6 h21
  have h25 : ¬ p false 0 3 := fun t => c212 h t h1 _x13 _x9 h21 _x18
  have h26 : p true 1 6 := Classical.byContradiction (fun t => c893 h h0 h23 h9 _x27 h5 h22 h14 t)
  have h27 : p true 4 5 := Classical.byContradiction (fun t => c19 h h24 t)
  have h28 : p true 0 3 := Classical.byContradiction (fun t => c3 h h25 t)
  exact c545 h h28 h3 h26 h20 h27 h4
theorem c11099 (_x19 : p false 4 5) (_x9 : ¬ p false 1 4) (_x23 : ¬ p true 0 2) (_x18 : p false 3 6) (_x36 : p true 2 6) (_x17 : ¬ p false 3 5) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c9 h _x9 t)
  have h6 : ¬ p true 5 6 := fun t => c817 h h5 _x29 h4 t _x36 h3
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c636 h h1 h2 _x13 t _x18 h7
  have h9 : p true 3 4 := Classical.byContradiction (fun t => c16 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p false 1 6 := fun t => c500 h h12 h1 _x19 _x13 h11 t
  have h14 : ¬ p true 2 5 := fun t => c7615 h t _x19 _x36 h7 _x18 h2 h3 _x29 _x9 _x17
  have h15 : ¬ p false 0 3 := fun t => c640 h t h2 _x13 _x19 h7 _x18
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : ¬ p true 0 3 := fun t => c7616 h h16 h9 h14 _x27 t _x36 h6 _x23 h3 _x29 h4
  exact c3 h h15 h17
theorem c11100 (_x25 : p true 0 4) (_x36 : p true 2 6) (_x22 : p true 0 1) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p true 4 6 := fun t => c157 h _x25 _x22 _x29 _x33 _x36 t
  have h7 : ¬ p true 1 5 := fun t => c63 h _x25 _x22 t _x38 _x33 h2
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h6)
  have h9 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h7)
  exact c490 h h3 h5 h9 h1 _x13 h8
theorem c11101 (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c11095 h t _x1 _x17 _x12 _x13 _x27 _x29)
  have h4 : ¬ p true 0 4 := fun t => c11100 h t h3 h2 h1 h0 _x13 _x27 _x29
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p true 0 2 := fun t => c11097 h t _x18 _x1 _x17 _x12 _x13 _x27 _x29
  have h12 : ¬ p false 1 4 := fun t => c11098 h t _x18 _x1 _x17 _x12 _x13 _x27 _x29
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : ¬ p false 4 5 := fun t => c11099 h t h12 h11 _x18 h3 _x17 _x13 _x27 _x29
  have h15 : ¬ p true 5 6 := fun t => c817 h h13 _x29 h1 t h3 h8
  have h16 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h18 : ¬ p true 1 6 := fun t => c815 h t _x29 h1 h16 h8 h3
  have h19 : ¬ p false 1 6 := fun t => c476 h h10 h5 _x13 h7 t h17
  exact c11 h h19 h18
theorem c11102 (_x21 : p false 5 6) (_x9 : p false 1 4) (_x39 : p true 3 6) (_x4 : p false 0 4) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h6 : ¬ p false 1 5 := fun t => c474 h h3 _x4 _x13 h1 t _x21
  have h7 : ¬ p false 2 5 := fun t => c466 h h3 _x4 _x9 h1 t _x21
  have h8 : ¬ p false 1 6 := fun t => c476 h h5 _x4 _x13 h1 t _x21
  have h9 : p true 1 5 := Classical.byContradiction (fun t => c10 h h6 t)
  have h10 : p true 2 5 := Classical.byContradiction (fun t => c14 h h7 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h8 t)
  have h12 : ¬ p true 1 4 := fun t => c833 h h9 t h2 _x36 _x39 _x38
  have h13 : ¬ p true 4 5 := fun t => c819 h h9 _x29 _x39 _x36 h2 t
  have h14 : ¬ p true 4 6 := fun t => c855 h h11 h9 _x38 _x33 h2 t
  have h15 : ¬ p true 3 4 := fun t => c853 h h11 h9 h10 h2 t _x39
  exact c3374 h _x33 h15 h10 h9 _x39 h12 h13 h14 _x38 _x29 h11 _x36
theorem c11103 (_x20 : ¬ p false 4 6) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h6 : ¬ p true 0 3 := fun t => c187 h t _x22 h0 h5 _x34 h2
  have h7 : ¬ p true 2 5 := fun t => c811 h h0 _x29 h1 t _x34 h5
  have h8 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h9 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  exact c10656 h h8 _x15 _x21 _x20 _x7 _x11 _x9 _x12 _x17 h9 _x13 h4
theorem c11104 (_x19 : p false 4 5) (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11095 h t _x1 _x17 _x12 _x13 _x27 _x29)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 0 4 := fun t => c11100 h t h0 h1 h2 h3 _x13 _x27 _x29
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : ¬ p false 3 6 := fun t => c11101 h t _x1 _x17 _x12 _x13 _x27 _x29
  have h7 : p true 3 6 := Classical.byContradiction (fun t => c18 h h6 t)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h8 h7 _x29 t _x17)
  have h10 : ¬ p false 5 6 := fun t => c11102 h t h9 h7 h5 h0 h2 h3 _x13 _x27 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c281 h t h1 _x29 h2 h11 h0
  have h13 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h12)
  have h14 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h15 : ¬ p true 1 4 := fun t => c817 h t _x29 h2 h11 h0 h14
  have h16 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h17 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h16)
  have h18 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h19 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h20 : ¬ p false 1 6 := fun t => c500 h h18 h19 _x19 _x13 h17 t
  have h21 : ¬ p false 2 6 := fun t => c498 h h18 h19 _x19 h9 h17 t
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  have h23 : ¬ p true 4 5 := fun t => c815 h h22 _x29 h2 t h14 h0
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c11103 h t h21 h20 h10 h9 h1 _x17 _x12 h17 _x13 h14 _x29)
  have h25 : ¬ p false 1 5 := fun t => c490 h h18 h19 t h17 _x13 h24
  have h26 : ¬ p false 2 5 := fun t => c494 h h18 h19 t h17 h9 h24
  have h27 : p true 1 5 := Classical.byContradiction (fun t => c10 h h25 t)
  have h28 : p true 2 5 := Classical.byContradiction (fun t => c14 h h26 t)
  have h29 : ¬ p true 3 4 := fun t => c11022 h h27 h13 t h9 h2 h0 _x13 h14 _x29
  have h30 : ¬ p true 4 6 := fun t => c855 h h22 h27 h2 h3 h14 t
  exact c3374 h h3 h29 h28 h27 h7 h15 h23 h30 h2 _x29 h22 h0
theorem c11105 (_x1 : ¬ p false 0 1) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h5 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c11095 h t _x1 _x17 _x12 _x13 _x27 _x29)
  have h7 : ¬ p true 0 4 := fun t => c11100 h t h6 h5 h0 h1 _x13 _x27 _x29
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c11101 h t _x1 _x17 _x12 _x13 _x27 _x29
  have h10 : p true 3 6 := Classical.byContradiction (fun t => c18 h h9 t)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c8000 h _x1 h4 h10 _x29 t _x17)
  have h12 : ¬ p false 5 6 := fun t => c11102 h t h11 h10 h8 h6 h0 h1 _x13 _x27 _x29
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 1 4 := fun t => c817 h t _x29 h0 h13 h6 h3
  have h15 : ¬ p true 0 2 := fun t => c281 h t h5 _x29 h0 h13 h6
  have h16 : ¬ p false 4 5 := fun t => c11104 h t _x1 _x17 _x12 _x13 _x27 _x29
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 1 6 := fun t => c815 h t _x29 h0 h17 h3 h6
  have h19 : ¬ p true 1 5 := fun t => c819 h t _x29 h10 h6 h3 h17
  exact c893 h h15 h7 h4 _x27 h2 h14 h19 h18
theorem c11106 (_x21 : p false 5 6) (_x18 : p false 3 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11105 h t _x17 _x12 _x13 _x27 _x29)
  have h1 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : ¬ p false 3 4 := fun t => c146 h h3 h0 h2 _x13 t _x18
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c382 h h3 h0 h2 _x13 t _x21
  have h11 : ¬ p false 4 6 := fun t => c384 h h9 h0 h2 _x13 t _x21
  have h12 : ¬ p false 1 4 := fun t => c396 h h9 h0 t _x13 _x15 _x21
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c10518 h _x21 h0 h12 h4 h2 _x12 t _x13 h3 _x29)
  have h15 : ¬ p false 1 3 := fun t => c374 h h3 h9 h14 h2 t _x18
  have h16 : ¬ p false 0 3 := fun t => c268 h t h0 h2 h14 _x21 _x18
  have h17 : p false 0 4 := Classical.byContradiction (fun t => c1634 h h16 h15 _x12 _x17 t h12 h10 h11)
  have h18 : ¬ p false 1 6 := fun t => c426 h h17 h0 t _x21 h14 _x13
  have h19 : ¬ p false 1 5 := fun t => c414 h h17 h0 t _x21 _x15 _x13
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  exact c855 h h20 h21 h5 h6 h7 h13
theorem c11107 (_x9 : p false 1 4) (_x42 : p true 5 6) (_x16 : ¬ p false 3 4) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 2 5 := Classical.byContradiction (fun t => c10492 h _x15 _x1 _x9 _x16 h2 _x12 t _x13 h4 _x29)
  have h8 : ¬ p false 4 5 := fun t => c498 h h4 h6 t _x9 h2 _x15
  have h9 : ¬ p false 1 6 := fun t => c496 h h4 h6 h7 _x13 _x9 t
  have h10 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h9 t)
  exact c791 h h11 _x29 h0 h3 h10 _x42
theorem c11108 (_x18 : p false 3 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11105 h t _x17 _x12 _x13 _x27 _x29)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p false 3 4 := fun t => c146 h h6 h0 h4 _x13 t _x18
  have h10 : ¬ p false 5 6 := fun t => c11106 h t _x18 _x15 _x17 _x12 _x13 _x27 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p false 1 4 := fun t => c11107 h t h11 h9 _x15 h0 _x12 _x13 _x27 _x29
  have h13 : p true 1 4 := Classical.byContradiction (fun t => c9 h h12 t)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c10517 h _x15 h0 h12 h9 h4 _x12 t _x13 h6 _x29)
  have h15 : ¬ p true 1 6 := fun t => c827 h t h13 h5 h2 h1 h11
  have h16 : ¬ p false 1 3 := fun t => c374 h h6 h8 h14 h4 t _x18
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : ¬ p false 4 5 := fun t => c500 h h6 h8 t _x13 h4 h17
  have h19 : ¬ p false 4 6 := fun t => c422 h h8 h0 h17 t _x13 h14
  have h20 : ¬ p false 0 3 := fun t => c366 h h8 t _x18 h17 h4 h14
  have h21 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h22 : p false 0 4 := Classical.byContradiction (fun t => c1634 h h20 h16 _x12 _x17 t h12 h18 h19)
  have h23 : ¬ p true 1 5 := fun t => c793 h t _x29 h2 h5 h21 h11
  have h24 : ¬ p false 1 5 := fun t => c480 h h8 h22 _x13 _x15 h17 t
  exact c10 h h24 h23
theorem c11109 (_x21 : p false 5 6) (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c11108 h t _x15 _x17 _x12 _x13 _x27 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11105 h t _x17 _x12 _x13 _x27 _x29)
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h4 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c382 h h7 h2 h5 _x13 t _x21
  have h11 : ¬ p false 4 6 := fun t => c384 h h9 h2 h5 _x13 t _x21
  have h12 : ¬ p false 1 4 := fun t => c396 h h9 h2 t _x13 _x15 _x21
  have h13 : ¬ p true 2 5 := fun t => c10515 h _x21 _x15 h2 h12 h5 _x12 t _x13 h7 _x29
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h15 : ¬ p true 0 2 := fun t => c7943 h t h8 h1 _x29 h12 _x17
  have h16 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h17 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h18 : ¬ p false 1 6 := fun t => c10668 h t _x21 h17 h5 h12 h2 _x12 h0 _x17 h16 _x13 h7 h9
  have h19 : p true 1 6 := Classical.byContradiction (fun t => c11 h h18 t)
  have h20 : ¬ p true 1 5 := fun t => c859 h h19 t h14 h6 h3 h1
  have h21 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h20)
  have h22 : ¬ p false 0 4 := fun t => c8501 h _x21 _x17 h7 t h17 _x13 h21 _x29
  exact c10513 h _x17 h21 h9 h17 h22 h11 _x21 h10 _x15 h12 h5 _x12
theorem c11110 (_x9 : p false 1 4) (_x42 : p true 5 6) (_x15 : p false 2 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p false 4 5 := fun t => c498 h h4 h6 t _x9 h2 _x15
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c11107 h _x9 _x42 t _x15 _x1 _x12 _x13 _x27 _x29)
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c10468 h _x15 _x1 _x9 h8 h2 _x12 t _x13 h4 h6)
  have h11 : ¬ p true 1 6 := fun t => c791 h t _x29 h0 h3 h9 _x42
  have h12 : ¬ p false 1 6 := fun t => c496 h h4 h6 h10 _x13 _x9 t
  exact c11 h h12 h11
theorem c11111 (_x15 : p false 2 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c11105 h t _x17 _x12 _x13 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : ¬ p false 3 6 := fun t => c11108 h t _x15 _x17 _x12 _x13 _x27 _x29
  have h5 : p true 3 6 := Classical.byContradiction (fun t => c18 h h4 t)
  have h6 : ¬ p false 5 6 := fun t => c11109 h t _x15 _x17 _x12 _x13 _x27 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p false 1 4 := fun t => c11110 h t h7 _x15 h0 _x12 _x13 _x27 _x29
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c9 h h8 t)
  have h10 : ¬ p false 1 5 := fun t => c8011 h t h7 h3 h5 _x29 h8 _x17
  have h11 : ¬ p true 1 5 := fun t => c829 h t h9 h2 h1 h5 h7
  exact c10 h h10 h11
theorem c11112 (_x9 : p false 1 4) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x36 : p true 2 6) (_x1 : p false 0 1) (_x38 : p true 3 5) (_x12 : ¬ p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p false 0 4 := fun t => c476 h h1 t _x13 _x7 _x11 _x21
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h2 t)
  have h4 : ¬ p false 4 6 := fun t => c384 h h1 _x1 _x7 _x13 t _x21
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p false 2 5 := fun t => c394 h _x6 _x1 _x9 _x13 t _x21
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c10493 h _x21 _x1 _x9 t _x7 _x12 h6 _x13 _x6 _x29)
  have h9 : ¬ p true 0 3 := fun t => c693 h h3 t _x38 h7 _x36 h5
  have h10 : ¬ p false 0 3 := fun t => c244 h _x6 t h8 _x13 _x7 _x11
  exact c3 h h10 h9
theorem c11113 (_x18 : p false 3 6) (_x35 : ¬ p true 2 5) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x32 : ¬ p true 1 6) (_x20 : ¬ p false 4 6) (_x19 : ¬ p false 4 5) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x7 : p false 1 2) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c14 h t _x35)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 3 := fun t => c374 h _x6 h2 h0 _x7 t _x18
  have h4 : ¬ p false 0 3 := fun t => c268 h t _x1 _x7 h0 _x21 _x18
  exact c6931 h h3 _x9 _x4 _x20 _x12 h4 _x29 _x19 _x35 _x32
theorem c11114 (_x21 : p false 5 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c11111 h t _x17 _x12 _x13 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c11105 h t _x17 _x12 _x13 _x27 _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h8 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : ¬ p false 4 5 := fun t => c382 h h7 h2 h5 _x13 t _x21
  have h11 : ¬ p false 4 6 := fun t => c384 h h9 h2 h5 _x13 t _x21
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h14 : ¬ p true 1 6 := fun t => c815 h t _x29 h3 h12 h6 h1
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 0 4 := fun t => c476 h h9 t _x13 h5 h15 _x21
  have h17 : p true 0 4 := Classical.byContradiction (fun t => c4 h h16 t)
  have h18 : ¬ p false 1 4 := fun t => c11112 h t h15 _x21 h1 h2 h3 _x12 h5 _x13 h7 _x29
  have h19 : p true 1 4 := Classical.byContradiction (fun t => c9 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c813 h h19 _x29 h3 t h1 h13
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 3 6 := fun t => c11113 h t h20 h18 h16 h14 h11 h10 _x21 h2 _x12 h5 h7 _x29
  have h23 : p true 3 6 := Classical.byContradiction (fun t => c18 h h22 t)
  have h24 : ¬ p false 0 2 := fun t => c10668 h h15 _x21 t h5 h18 h2 _x12 h22 _x17 h21 _x13 h7 h9
  have h25 : ¬ p true 0 2 := fun t => c223 h h17 t h1 h23 _x29 h19
  exact c2 h h24 h25
theorem c11115 (_x19 : p false 4 5) (_x20 : ¬ p false 4 6) (_x18 : p false 3 6) (_x9 : p false 1 4) (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x1 : p false 0 1) (_x12 : ¬ p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c146 h _x6 _x1 _x7 _x13 t _x18
  have h1 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 _x19 _x13 _x7 t
  exact c10495 h _x18 _x20 h1 _x19 _x21 _x15 _x1 _x9 h0 _x12 _x6 _x5
theorem c11116 (_x18 : p false 3 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 2 6 := fun t => c11111 h t _x17 _x12 _x13 _x27 _x29
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c15 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h4 : ¬ p false 5 6 := fun t => c11114 h t _x17 _x12 _x13 _x27 _x29
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h4 t)
  have h6 : ¬ p true 1 4 := fun t => c817 h t _x29 h3 h5 h1 h2
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h6)
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c11105 h t _x17 _x12 _x13 _x27 _x29)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h11 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h10)
  have h12 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h13 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c146 h h12 h8 h11 _x13 t _x18
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h15 t)
  have h17 : ¬ p true 1 5 := fun t => c805 h t _x29 h16 h2 h1 h5
  have h18 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h17)
  have h19 : ¬ p false 4 6 := fun t => c490 h h12 h14 h18 h11 _x13 t
  have h20 : p true 4 6 := Classical.byContradiction (fun t => c20 h h19 t)
  have h21 : ¬ p false 4 5 := fun t => c11115 h t h19 _x18 h7 h4 h0 h8 _x12 h11 _x13 h12 h14
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h23 : ¬ p true 1 6 := fun t => c815 h t _x29 h3 h22 h2 h1
  have h24 : ¬ p true 2 5 := fun t => c3002 h h5 h20 h9 h1 h22 h2 h3 h16 t
  have h25 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h23)
  have h26 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h24)
  exact c496 h h12 h14 h26 _x13 h7 h25
theorem c11117 (_x35 : p true 2 5) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x42 : p true 5 6) (_x36 : p true 2 6) (_x38 : p true 3 5) (_x33 : p true 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h1 : ¬ p true 4 5 := fun t => c815 h _x32 _x29 _x38 t h0 _x36
  have h2 : ¬ p true 1 4 := fun t => c817 h t _x29 _x38 _x42 _x36 h0
  have h3 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : ¬ p true 4 6 := fun t => c811 h _x32 _x29 _x38 _x35 h0 t
  have h9 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h8)
  have h10 : ¬ p true 1 5 := fun t => c3142 h h2 _x33 _x32 h1 _x42 t _x39 _x36 h8 _x35 _x29
  have h11 : ¬ p false 1 5 := fun t => c490 h h5 h7 t h4 _x13 h9
  exact c10 h h11 h10
theorem c11118 (_x11 : ¬ p false 1 6) (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 3 6 := fun t => c11116 h t _x17 _x12 _x13 _x27 _x29
  have h1 : p true 3 6 := Classical.byContradiction (fun t => c18 h h0 t)
  have h2 : ¬ p false 2 6 := fun t => c11111 h t _x17 _x12 _x13 _x27 _x29
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h6 : ¬ p false 5 6 := fun t => c11114 h t _x17 _x12 _x13 _x27 _x29
  have h7 : p true 5 6 := Classical.byContradiction (fun t => c21 h h6 t)
  have h8 : ¬ p true 1 4 := fun t => c817 h t _x29 h5 h7 h3 h4
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h8)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c11105 h t _x17 _x12 _x13 _x27 _x29)
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h12 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h13 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h12)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h18 : ¬ p true 2 5 := fun t => c11117 h t h17 h1 h7 h3 h5 h11 _x13 _x27 _x29
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c494 h h14 h16 h19 h13 h9 t
  have h21 : ¬ p false 1 5 := fun t => c10662 h h20 t h16 h2 h6 _x11 h9 h10 _x12 _x17 h19 _x13
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : p true 1 5 := Classical.byContradiction (fun t => c10 h h21 t)
  exact c793 h h23 _x29 h11 h4 h22 h7
theorem c11119 (_x17 : ¬ p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h1 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h2 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h1)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h _x17 t)
  have h8 : ¬ p false 2 6 := fun t => c11111 h t _x17 _x12 _x13 _x27 _x29
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h h8 t)
  have h10 : ¬ p false 5 6 := fun t => c11114 h t _x17 _x12 _x13 _x27 _x29
  have h11 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h12 : ¬ p true 1 4 := fun t => c817 h t _x29 h7 h11 h9 h3
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t h12)
  have h14 : ¬ p false 3 6 := fun t => c11116 h t _x17 _x12 _x13 _x27 _x29
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11118 h t _x17 _x12 _x13 _x27 _x29)
  have h17 : ¬ p false 4 5 := fun t => c500 h h4 h6 t _x13 h2 h16
  have h18 : ¬ p false 2 5 := fun t => c496 h h4 h6 t _x13 h13 h16
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h17 t)
  have h20 : p true 2 5 := Classical.byContradiction (fun t => c14 h h18 t)
  have h21 : ¬ p true 1 6 := fun t => c815 h t _x29 h7 h19 h3 h9
  have h22 : ¬ p true 1 5 := fun t => c819 h t _x29 h15 h9 h3 h19
  have h23 : ¬ p true 3 4 := fun t => c2973 h h3 h11 h0 h20 h9 h19 h15 h7 t
  have h24 : p true 0 2 := Classical.byContradiction (fun t => c10500 h h22 t h1 h12 h21 h19 h11 h9 h0 _x27 h5)
  have h25 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h23)
  have h26 : ¬ p true 0 3 := fun t => c641 h t h24 h3 h19 h11 h15
  have h27 : ¬ p false 0 3 := fun t => c244 h h4 t h25 _x13 h2 h16
  exact c3 h h27 h26
theorem c11120 (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x12 : ¬ p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 3 4 := fun t => c736 h _x6 h2 _x17 t _x13 _x15
  have h4 : ¬ p false 0 4 := fun t => c468 h h2 t _x9 _x7 _x15 _x21
  have h5 : p false 2 5 := Classical.byContradiction (fun t => c10485 h _x15 h0 _x9 h3 _x7 _x12 t _x13 _x6 _x29)
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c10825 h _x21 h4 _x7 _x9 _x1 t _x17 h5 _x13 _x6 _x29)
  exact c494 h _x6 h2 h5 _x7 _x9 h6
theorem c11121 (_x19 : p false 4 5) (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h4 t _x13 h5
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p false 0 2 := fun t => c638 h h3 t _x13 _x19 h4 h0
  have h13 : ¬ p false 1 6 := fun t => c500 h h3 h2 _x19 _x13 h10 t
  have h14 : ¬ p false 0 3 := fun t => c694 h h3 t h4 _x19 _x13 h5
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h14 t)
  have h18 : ¬ p true 3 5 := fun t => c11086 h h15 _x39 _x36 _x22 t h8 _x13 _x27 _x29
  have h19 : ¬ p true 2 5 := fun t => c10502 h h15 _x19 h5 _x22 _x30 h7 h10 h8 t _x13 h3 h2
  have h20 : ¬ p true 4 6 := fun t => c189 h h15 _x22 h16 t h7 h8
  have h21 : p true 4 5 := Classical.byContradiction (fun t => c1893 h h1 h19 h18 t _x27 _x36 _x39 h20)
  have h22 : p true 1 5 := Classical.byContradiction (fun t => c10899 h _x39 h19 h18 t h17 _x22 h8 _x36 h11 _x27 h1)
  exact c69 h h15 _x22 h22 h21 h7 h8
theorem c11122 (_x39 : ¬ p true 3 6) (_x30 : p true 1 4) (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h6 : ¬ p false 3 4 := fun t => c736 h h3 h2 h4 t _x13 h5
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 0 4 := fun t => c712 h h2 t _x13 h5 h11 h4
  have h13 : p true 0 4 := Classical.byContradiction (fun t => c4 h h12 t)
  have h14 : ¬ p false 4 5 := fun t => c11121 h t _x39 _x30 h0 _x36 _x12 _x13 _x27 _x29
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c37 h h13 h0 _x29 h8 t h15
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 0 2 := fun t => c10852 h h11 h10 h2 t h6 _x1 h4 h17 _x13 h3
  have h19 : p true 0 2 := Classical.byContradiction (fun t => c2 h h18 t)
  have h20 : ¬ p true 3 5 := fun t => c11086 h h19 _x39 _x36 h0 t h8 _x13 _x27 _x29
  have h21 : ¬ p true 1 5 := fun t => c69 h h19 h0 t h15 h7 h8
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c1911 h h1 h21 h16 h20 _x27 t _x36 _x39)
  have h23 : p true 4 6 := Classical.byContradiction (fun t => c1908 h h1 h21 h16 h20 _x27 _x36 _x39 t)
  exact c189 h h19 h0 h22 h23 h7 h8
theorem c11123 (_x19 : p false 4 5) (_x39 : p true 3 6) (_x1 : ¬ p false 0 1) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x12 : ¬ p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p false 1 6 := fun t => c500 h _x6 _x5 _x19 _x13 _x7 t
  have h3 : ¬ p false 0 4 := fun t => c10953 h _x19 _x7 t _x17 _x15 _x1 _x12 _x13 _x6 _x5
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h h2 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h3 t)
  exact c183 h h5 h0 h4 _x39 h1 _x34
theorem c11124 (_x32 : p true 1 6) (_x40 : p true 4 5) (_x39 : p true 3 6) (_x30 : p true 1 4) (_x22 : p true 0 1) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p true 0 4 := fun t => c183 h t _x22 _x32 _x39 _x33 _x34
  have h1 : ¬ p true 1 5 := fun t => c859 h _x32 t _x40 _x34 _x33 _x39
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h0)
  have h3 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h1)
  exact c10756 h h3 h2 _x7 _x39 _x15 _x30 _x22 _x17 _x13 _x6
theorem c11125 (_x1 : ¬ p false 0 1) (_x21 : p false 5 6) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h4 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 1 3 := fun t => c378 h h2 h1 h3 t h5 h6
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h11 : ¬ p false 1 4 := fun t => c11120 h t _x1 _x21 h6 h3 _x12 h5 _x13 h2 _x29
  have h12 : p true 1 4 := Classical.byContradiction (fun t => c9 h h11 t)
  have h13 : p true 3 6 := Classical.byContradiction (fun t => c11122 h t h12 _x1 _x36 _x12 _x13 _x27 _x29)
  have h14 : ¬ p false 4 5 := fun t => c11123 h t h13 _x1 h6 h3 _x12 h5 _x13 h9 h2 h1
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c19 h h14 t)
  have h16 : ¬ p true 1 6 := fun t => c11124 h t h15 h13 h12 h10 h6 h3 h8 h5 _x13 h9 h2
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c476 h h1 t _x13 h5 h17 _x21
  have h19 : p true 0 4 := Classical.byContradiction (fun t => c4 h h18 t)
  have h20 : ¬ p true 2 5 := fun t => c37 h h19 h10 _x29 h8 t h15
  have h21 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  have h22 : ¬ p false 0 3 := fun t => c364 h h2 t h3 h21 h5 h17
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h22 t)
  have h24 : p false 4 6 := Classical.byContradiction (fun t => c6931 h h7 h11 h18 t _x12 h22 _x29 h14 h20 h16)
  have h25 : ¬ p true 1 5 := fun t => c67 h h23 h10 t h15 h9 h8
  have h26 : ¬ p false 1 5 := fun t => c490 h h2 h1 t h5 _x13 h24
  exact c10 h h26 h25
theorem c11126 (_x21 : p false 5 6) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h4 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h5 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h4)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 1 3 := fun t => c378 h h2 h1 h3 t h5 h6
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c11125 h t _x21 _x36 _x12 _x13 _x27 _x29)
  have h11 : ¬ p false 3 6 := fun t => c270 h h1 h10 h5 h6 t h3
  have h12 : ¬ p false 4 5 := fun t => c382 h h2 h10 h5 _x13 t _x21
  have h13 : ¬ p false 4 6 := fun t => c384 h h1 h10 h5 _x13 t _x21
  have h14 : ¬ p false 0 3 := fun t => c272 h t h10 h5 h6 _x21 h3
  have h15 : ¬ p false 1 4 := fun t => c396 h h1 h10 t _x13 h6 _x21
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h11 t)
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h18 : p false 0 4 := Classical.byContradiction (fun t => c1629 h h14 h7 _x12 h11 t h15 h12 h13)
  have h19 : ¬ p false 1 5 := fun t => c414 h h18 h10 t _x21 h6 _x13
  have h20 : ¬ p false 1 6 := fun t => c476 h h1 h18 _x13 h5 t _x21
  have h21 : p true 1 5 := Classical.byContradiction (fun t => c10 h h19 t)
  have h22 : p true 1 6 := Classical.byContradiction (fun t => c11 h h20 t)
  exact c859 h h22 h21 h17 h9 h8 h16
theorem c11127 (_x9 : p false 1 4) (_x22 : p true 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c11126 h t _x36 _x12 _x13 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h7 : ¬ p false 3 4 := fun t => c736 h h4 h3 h5 t _x13 h6
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h9 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h10 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h9)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : ¬ p false 1 5 := fun t => c492 h h4 h3 t _x9 _x13 h6
  have h13 : p false 2 5 := Classical.byContradiction (fun t => c10485 h h6 _x22 _x9 h7 h10 _x12 t _x13 h4 _x29)
  have h14 : p true 1 5 := Classical.byContradiction (fun t => c10 h h12 t)
  have h15 : ¬ p false 4 6 := fun t => c494 h h4 h3 h13 h10 _x9 t
  have h16 : ¬ p true 4 6 := fun t => c793 h h14 _x29 h8 h11 t h1
  exact c20 h h15 h16
theorem c11128 (_x1 : ¬ p false 0 1) (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c11126 h t _x36 _x12 _x13 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h6 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 1 3 := fun t => c378 h h4 h3 h5 t h7 h8
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h11 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h12 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h13 : ¬ p false 1 4 := fun t => c11127 h t h12 _x36 _x12 _x13 _x27 _x29
  have h14 : p true 1 4 := Classical.byContradiction (fun t => c9 h h13 t)
  have h15 : p true 3 6 := Classical.byContradiction (fun t => c11122 h t h14 _x1 _x36 _x12 _x13 _x27 _x29)
  have h16 : ¬ p false 4 5 := fun t => c11123 h t h15 _x1 h8 h5 _x12 h7 _x13 h11 h4 h3
  have h17 : ¬ p true 2 5 := fun t => c825 h h14 _x29 h15 h1 t h11
  have h18 : ¬ p true 1 5 := fun t => c829 h t h14 h11 h10 h15 h1
  have h19 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h18)
  have h21 : ¬ p true 1 6 := fun t => c791 h t _x29 h10 h11 h19 h1
  have h22 : ¬ p false 4 6 := fun t => c490 h h4 h3 h20 h7 _x13 t
  have h23 : ¬ p false 0 4 := fun t => c10756 h h20 t h7 h15 h8 h14 h12 h5 _x13 h4
  have h24 : ¬ p false 0 3 := fun t => c362 h h4 t h5 h20 h7 h8
  exact c6931 h h9 h13 h23 h22 _x12 h24 _x29 h16 h17 h21
theorem c11129 (_x36 : ¬ p true 2 6) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h1 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h2 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h3 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h2)
  have h4 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h5 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h9 : ¬ p false 3 4 := fun t => c736 h h5 h7 h0 t _x13 h8
  have h10 : ¬ p false 1 3 := fun t => c378 h h5 h7 h0 t h3 h8
  have h11 : ¬ p false 5 6 := fun t => c11126 h t _x36 _x12 _x13 _x27 _x29
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c11128 h t _x36 _x12 _x13 _x27 _x29)
  have h14 : ¬ p false 3 6 := fun t => c270 h h7 h13 h3 h8 t h0
  have h15 : ¬ p false 1 4 := fun t => c11110 h t h12 h8 h13 _x12 _x13 _x27 _x29
  have h16 : p true 3 6 := Classical.byContradiction (fun t => c18 h h14 t)
  have h17 : p true 1 4 := Classical.byContradiction (fun t => c9 h h15 t)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c10517 h h8 h13 h15 h9 h3 _x12 t _x13 h5 _x29)
  have h19 : ¬ p true 1 5 := fun t => c829 h t h17 h4 h1 h16 h12
  have h20 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h21 : ¬ p false 4 5 := fun t => c410 h h5 h13 h20 t _x13 h8
  have h22 : ¬ p false 4 6 := fun t => c490 h h5 h7 h20 h3 _x13 t
  have h23 : ¬ p false 0 3 := fun t => c362 h h5 t h0 h20 h3 h8
  have h24 : p true 4 5 := Classical.byContradiction (fun t => c19 h h21 t)
  have h25 : p false 0 4 := Classical.byContradiction (fun t => c1629 h h23 h10 _x12 h14 t h15 h21 h22)
  have h26 : ¬ p true 1 6 := fun t => c791 h t _x29 h1 h4 h24 h12
  have h27 : ¬ p false 1 6 := fun t => c478 h h5 h25 _x13 h18 h20 t
  exact c11 h h27 h26
theorem c11130 (_x19 : p false 4 5) (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c500 h h8 h10 _x19 _x13 h6 t
  have h12 : ¬ p false 0 2 := fun t => c430 h h8 t h6 _x9 _x19 _x21
  have h13 : ¬ p false 3 4 := fun t => c10961 h t h6 _x19 h0 _x9 _x1 _x12 _x13 h8 h10
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h16 : p true 3 4 := Classical.byContradiction (fun t => c16 h h13 t)
  have h17 : ¬ p true 0 3 := fun t => c181 h t h1 h14 h2 h7 h16
  have h18 : ¬ p true 4 6 := fun t => c161 h h15 h1 _x29 h16 t h2
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h20 : ¬ p false 2 5 := fun t => c10691 h _x39 h18 _x9 h1 h4 h3 t _x13 _x27 h9
  exact c10338 h _x19 h19 _x1 h12 _x9 h0 _x12 h20 _x13 h8 _x29
theorem c11131 (_x21 : p false 5 6) (_x39 : ¬ p true 3 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 2 6 := fun t => c11120 h _x9 _x1 _x21 t h3 _x12 h6 _x13 h8 _x29
  have h12 : ¬ p false 4 5 := fun t => c11130 h t _x21 _x39 _x9 _x1 _x12 _x13 _x27 _x29
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p false 3 4 := fun t => c10990 h t h13 _x39 h3 h11 _x1 _x12 h2 _x13 _x27 _x29
  have h15 : p true 3 4 := Classical.byContradiction (fun t => c16 h h14 t)
  have h16 : ¬ p true 1 5 := fun t => c10992 h t _x21 h15 h13 h3 h1 h4 h2 _x13 h7 _x29
  have h17 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h16)
  have h18 : ¬ p false 0 4 := fun t => c590 h h8 t _x9 h17 h3 h0
  have h19 : ¬ p false 4 6 := fun t => c490 h h8 h10 h17 h6 _x13 t
  have h20 : ¬ p false 0 2 := fun t => c442 h h8 t _x13 _x9 h17 _x21
  have h21 : ¬ p false 2 5 := fun t => c10825 h _x21 h18 h6 _x9 _x1 h19 h3 t _x13 h8 _x29
  exact c1468 h h20 _x12 h21 h11 h18 h14 h12 h19
theorem c11132 (_x19 : p false 4 5) (_x39 : ¬ p true 3 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 5 6 := fun t => c11131 h t _x39 _x9 _x1 _x12 _x13 _x27 _x29
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h h0 t)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h7 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h8 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h7)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : ¬ p false 3 4 := fun t => c10961 h t h8 _x19 h2 _x9 _x1 _x12 _x13 h9 h11
  have h13 : ¬ p false 0 2 := fun t => c638 h h9 t _x13 _x19 h5 h2
  have h14 : p true 3 4 := Classical.byContradiction (fun t => c16 h h12 t)
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h13 t)
  have h16 : ¬ p true 4 6 := fun t => c161 h h15 h3 _x29 h14 t h4
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c10487 h h15 h1 _x19 h4 _x1 _x9 h14 h8 _x12 t _x13 h9 _x29)
  exact c10691 h _x39 h16 _x9 h3 h6 h5 h17 _x13 _x27 h10
theorem c11133 (_x39 : ¬ p true 3 6) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h8 : ¬ p false 5 6 := fun t => c11131 h t _x39 _x9 _x1 _x12 _x13 _x27 _x29
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h10 : ¬ p false 4 5 := fun t => c11132 h t _x39 _x9 _x1 _x12 _x13 _x27 _x29
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c791 h t _x29 h2 h3 h11 h9
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 0 4 := fun t => c592 h h6 t _x9 h13 h7 h1
  have h15 : ¬ p false 2 5 := fun t => c496 h h4 h6 t _x13 _x9 h13
  have h16 : p true 0 4 := Classical.byContradiction (fun t => c4 h h14 t)
  have h17 : p true 2 5 := Classical.byContradiction (fun t => c14 h h15 t)
  exact c37 h h16 h0 _x29 h2 h17 h11
theorem c11134 (_x21 : p false 5 6) (_x15 : ¬ p false 2 6) (_x11 : ¬ p false 1 6) (_x19 : p false 4 5) (_x4 : p false 0 4) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x7 : p false 1 2) (_x13 : p false 2 4) (_x6 : p false 0 6) : False := by
  have h0 : ¬ p false 2 5 := fun t => c466 h _x6 _x4 _x9 _x7 t _x21
  exact c10486 h _x21 _x4 _x11 _x19 _x15 _x1 _x9 _x7 _x12 h0 _x13 _x6
theorem c11135 (_x35 : p true 2 5) (_x42 : p true 5 6) (_x32 : p true 1 6) (_x39 : p true 3 6) (_x9 : p false 1 4) (_x22 : p true 0 1) (_x17 : p false 3 5) (_x7 : p false 1 2) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h0)
  have h2 : ¬ p true 3 4 := fun t => c803 h _x32 _x29 t _x34 _x35 _x42
  have h3 : ¬ p true 0 2 := fun t => c285 h t _x22 _x29 _x39 _x42 _x35
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c16 h t h2)
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  exact c74 h h1 h5 _x7 _x9 h4 _x17
theorem c11136 (_x19 : p false 4 5) (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 3 6 := Classical.byContradiction (fun t => c11133 h t _x9 _x1 _x12 _x13 _x27 _x29)
  have h4 : ¬ p true 0 4 := fun t => c163 h t h2 _x29 h3 h0 h1
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h4)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h7 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h8 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h9 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h8)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p false 1 6 := fun t => c500 h h10 h12 _x19 _x13 h9 t
  have h14 : ¬ p false 2 6 := fun t => c10953 h _x19 h9 h5 h6 t _x1 _x12 _x13 h10 h12
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h16 : ¬ p false 5 6 := fun t => c11134 h t h14 h13 _x19 h5 _x9 _x1 _x12 h9 _x13 h10
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h16 t)
  have h18 : ¬ p true 2 5 := fun t => c11135 h t h17 h15 h3 _x9 h2 h6 h9 h1 _x29
  have h19 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h18)
  have h20 : ¬ p false 4 6 := fun t => c494 h h10 h12 h19 h9 _x9 t
  have h21 : ¬ p false 0 3 := fun t => c128 h h5 t h6 h19 h9 _x9
  have h22 : p true 4 6 := Classical.byContradiction (fun t => c20 h h20 t)
  have h23 : p true 0 3 := Classical.byContradiction (fun t => c3 h h21 t)
  exact c187 h h23 h2 h15 h22 h1 h7
theorem c11137 (_x9 : p false 1 4) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 3 6 := Classical.byContradiction (fun t => c11133 h t _x9 _x1 _x12 _x13 _x27 _x29)
  have h10 : ¬ p true 0 4 := fun t => c163 h t h0 _x29 h9 h1 h5
  have h11 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h10)
  have h12 : ¬ p false 4 5 := fun t => c11136 h t _x9 _x1 _x12 _x13 _x27 _x29
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 1 5 := fun t => c819 h t _x29 h9 h1 h5 h13
  have h15 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c490 h h6 h8 h15 h4 _x13 t
  have h17 : ¬ p false 5 6 := fun t => c474 h h6 h11 _x13 h4 h15 t
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h16 t)
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c21 h h17 t)
  have h20 : ¬ p true 0 2 := fun t => c165 h t h0 _x29 h9 h18 h5
  have h21 : ¬ p true 1 4 := fun t => c7982 h h2 h15 h13 h1 h0 h18 h4 _x13 h6 _x29 t
  have h22 : ¬ p true 1 6 := fun t => c791 h t _x29 h2 h5 h13 h19
  exact c10500 h h14 h20 h3 h21 h22 h13 h19 h1 h2 _x27 h7
theorem c11138 (_x15 : p false 2 6) (_x32 : p true 1 6) (_x19 : p false 4 5) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x13 : p false 2 4) (_x34 : p true 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h1 : ¬ p false 0 3 := fun t => c694 h _x6 t _x17 _x19 _x13 _x15
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  exact c181 h h3 _x22 _x32 _x36 _x34 h2
theorem c11139 (_x19 : p false 4 5) (_x18 : p false 3 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11137 h t _x1 _x12 _x13 _x27 _x29
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h4 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h5 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h6 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h5)
  have h7 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 1 6 := fun t => c500 h h8 h10 _x19 _x13 h6 t
  have h12 : ¬ p false 0 2 := fun t => c638 h h8 t _x13 _x19 h3 _x18
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  have h14 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h15 : ¬ p false 2 6 := fun t => c11138 h t h13 _x19 h1 h2 h3 _x13 h7 h8 h10
  have h16 : ¬ p false 3 4 := fun t => c10987 h t h6 h14 _x19 _x18 h15 _x1 _x12 _x13 _x27 _x29
  have h17 : p true 3 4 := Classical.byContradiction (fun t => c16 h h16 t)
  have h18 : ¬ p true 0 4 := fun t => c179 h t h1 h13 h2 h4 h17
  have h19 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h18)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c10508 h _x19 h15 _x1 h0 h17 h6 _x12 t _x13 h8 h10)
  exact c710 h h8 h19 _x13 h20 h3 _x18
theorem c11140 (_x15 : p false 2 6) (_x32 : p true 1 6) (_x18 : p false 3 6) (_x22 : p true 0 1) (_x36 : p true 2 6) (_x17 : p false 3 5) (_x33 : p true 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 4 := fun t => c736 h _x6 _x5 _x17 t _x13 _x15
  have h1 : ¬ p false 0 4 := fun t => c712 h _x5 t _x13 _x15 _x18 _x17
  have h2 : p true 3 4 := Classical.byContradiction (fun t => c16 h h0 t)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c4 h h1 t)
  exact c179 h h3 _x22 _x32 _x36 _x33 h2
theorem c11141 (_x32 : p true 1 6) (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11137 h t _x1 _x12 _x13 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h5 : ¬ p false 4 5 := fun t => c11139 h t h4 _x1 _x12 _x13 _x27 _x29
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p true 5 6 := fun t => c801 h h1 _x29 h2 h3 t h6
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h11 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h12 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h11)
  have h13 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h14 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h15 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p false 2 6 := fun t => c11140 h t _x32 h4 h9 h3 h10 h2 _x13 h14 h16
  have h18 : ¬ p false 3 4 := fun t => c10990 h t h6 _x39 h10 h17 _x1 _x12 h3 _x13 _x27 _x29
  have h19 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h20 : ¬ p true 0 3 := fun t => c181 h t h9 _x32 h3 h13 h19
  have h21 : ¬ p true 0 4 := fun t => c179 h t h9 _x32 h3 h2 h19
  have h22 : ¬ p true 1 5 := fun t => c10992 h t h8 h19 h6 h10 h9 h2 h3 _x13 h13 _x29
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h24 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h21)
  have h25 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h22)
  exact c126 h h24 h23 h10 h25 h12 _x13
theorem c11142 (_x39 : ¬ p true 3 6) (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 1 4 := fun t => c11137 h t _x1 _x12 _x13 _x27 _x29
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c9 h h0 t)
  have h2 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h3 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h6 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h7 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h6)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p false 3 6 := Classical.byContradiction (fun t => c18 h t _x39)
  have h12 : ¬ p false 4 5 := fun t => c11139 h t h11 _x1 _x12 _x13 _x27 _x29
  have h13 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c801 h h1 _x29 h5 h3 t h13
  have h15 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h16 : ¬ p true 1 6 := fun t => c11141 h t _x39 _x1 _x12 _x13 _x27 _x29
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h18 : ¬ p false 3 4 := fun t => c754 h h17 h7 _x13 t h4 h15
  have h19 : ¬ p false 0 4 := fun t => c476 h h10 t _x13 h7 h17 h15
  have h20 : ¬ p false 0 2 := fun t => c318 h h10 t h7 h17 h11 h4
  have h21 : p true 3 4 := Classical.byContradiction (fun t => c16 h h18 t)
  have h22 : p true 0 4 := Classical.byContradiction (fun t => c4 h h19 t)
  have h23 : p true 0 2 := Classical.byContradiction (fun t => c2 h h20 t)
  have h24 : ¬ p true 1 5 := fun t => c10992 h t h15 h21 h13 h4 h2 h5 h3 _x13 h8 _x29
  have h25 : ¬ p true 4 6 := fun t => c157 h h22 h2 _x29 h5 h3 t
  have h26 : ¬ p true 3 5 := fun t => c11100 h h22 h3 h2 t h5 _x13 _x27 _x29
  exact c10719 h h24 h26 h16 h23 h21 _x39 h25 h2 _x27 _x29
theorem c11143 (_x16 : p false 3 4) (_x15 : ¬ p false 2 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x3 : p false 0 3) (_x9 : ¬ p false 1 4) (_x1 : ¬ p false 0 1) (_x17 : p false 3 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x6 : p false 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p false 0 2 := fun t => c634 h _x6 t _x13 _x16 _x17 _x21
  have h1 : ¬ p false 2 5 := fun t => c682 h _x6 _x3 _x16 _x13 t _x21
  exact c10320 h _x16 _x15 _x19 _x3 h0 _x1 _x9 _x21 _x12 h1 _x6 _x29
theorem c11144 (_x1 : ¬ p false 0 1) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h3 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h4 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h3)
  have h5 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h7 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h10 : ¬ p false 1 4 := fun t => c11137 h t _x1 _x12 _x13 _x27 _x29
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c9 h h10 t)
  have h12 : p true 3 6 := Classical.byContradiction (fun t => c11142 h t _x1 _x12 _x13 _x27 _x29)
  have h13 : ¬ p true 0 4 := fun t => c163 h t h9 _x29 h12 h0 h5
  have h14 : ¬ p true 0 3 := fun t => c169 h t h9 h11 h5 h0 h12
  have h15 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h13)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : ¬ p false 1 5 := fun t => c126 h h15 h16 h1 t h4 _x13
  have h18 : p true 1 5 := Classical.byContradiction (fun t => c10 h h17 t)
  have h19 : ¬ p true 3 5 := fun t => c833 h h18 h11 h5 h0 h12 t
  have h20 : ¬ p true 4 5 := fun t => c819 h h18 _x29 h12 h0 h5 t
  have h21 : ¬ p true 5 6 := fun t => c829 h h18 h11 h5 h2 h12 t
  have h22 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h20)
  have h23 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h21)
  have h24 : ¬ p false 2 6 := fun t => c11123 h h22 h12 _x1 t h1 _x12 h4 _x13 h5 h6 h8
  have h25 : ¬ p false 3 4 := fun t => c11143 h t h24 h23 h22 h16 h10 _x1 h1 _x12 _x13 h6 _x29
  have h26 : p true 3 4 := Classical.byContradiction (fun t => c16 h h25 t)
  have h27 : ¬ p true 0 2 := fun t => c173 h t h9 h11 h26 h12 h0
  have h28 : ¬ p true 2 5 := fun t => c841 h h18 h11 h26 h12 h0 t
  exact c1087 h h27 h14 h13 _x27 h28 h19 h20 h21
theorem c11145 (_x19 : p false 4 5) (_x35 : p true 2 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c11144 h t _x12 _x13 _x27 _x29)
  have h6 : ¬ p false 3 4 := fun t => c26 h h3 h5 h1 _x13 t h4
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h9 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h10 : ¬ p false 5 6 := fun t => c382 h h9 h5 h1 _x13 _x19 t
  have h11 : ¬ p false 1 6 := fun t => c500 h h9 h3 _x19 _x13 h1 t
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h10 t)
  have h13 : p true 1 6 := Classical.byContradiction (fun t => c11 h h11 t)
  exact c803 h h13 _x29 h7 h8 _x35 h12
theorem c11146 (_x18 : p false 3 6) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c11144 h t _x12 _x13 _x27 _x29)
  have h6 : ¬ p false 3 4 := fun t => c26 h h3 h5 h1 _x13 t h4
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h9 : p true 2 3 := Classical.byContradiction (fun t => c12 h _x12 t)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 2 5 := fun t => c266 h h10 h5 h1 t h4 _x18
  have h12 : p true 2 5 := Classical.byContradiction (fun t => c14 h h11 t)
  have h13 : ¬ p false 4 5 := fun t => c11145 h t h12 _x12 _x13 _x27 _x29
  have h14 : p true 4 5 := Classical.byContradiction (fun t => c19 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c807 h t _x29 h7 h14 h12 h8
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h17 : ¬ p false 0 2 := fun t => c318 h h3 t h1 h16 _x18 h4
  have h18 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h19 : ¬ p false 1 4 := fun t => c10499 h h18 h14 h5 t h6 h1 _x12 h11 _x13 _x27 _x29
  have h20 : p true 1 4 := Classical.byContradiction (fun t => c9 h h19 t)
  have h21 : ¬ p false 5 6 := fun t => c10518 h t h5 h19 h6 h1 _x12 h11 _x13 h10 _x29
  have h22 : ¬ p true 5 6 := fun t => c801 h h20 _x29 h9 h8 t h14
  exact c21 h h21 h22
theorem c11147 (_x19 : p false 4 5) (_x12 : ¬ p false 2 3) (_x13 : p false 2 4) (_x27 : ¬ p true 0 6) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 1 2 := fun t => c11085 h t _x13 _x27 _x29
  have h1 : p false 1 2 := Classical.byContradiction (fun t => c7 h t h0)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c11119 h t _x12 _x13 _x27 _x29)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c11144 h t _x12 _x13 _x27 _x29)
  have h6 : ¬ p false 3 4 := fun t => c26 h h3 h5 h1 _x13 t h4
  have h7 : p true 3 4 := Classical.byContradiction (fun t => c16 h h6 t)
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c11129 h t _x12 _x13 _x27 _x29)
  have h9 : p true 2 4 := Classical.byContradiction (fun t => c10884 h t _x27 _x29)
  have h10 : p false 0 6 := Classical.byContradiction (fun t => c6 h t _x27)
  have h11 : ¬ p false 5 6 := fun t => c382 h h10 h5 h1 _x13 _x19 t
  have h12 : ¬ p false 0 3 := fun t => c28 h t h5 h1 _x13 _x19 h4
  have h13 : ¬ p false 1 6 := fun t => c500 h h10 h3 _x19 _x13 h1 t
  have h14 : ¬ p true 2 5 := fun t => c11145 h _x19 t _x12 _x13 _x27 _x29
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h16 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h13 t)
  have h18 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h14)
  have h19 : ¬ p true 1 5 := fun t => c805 h t _x29 h7 h9 h8 h15
  have h20 : ¬ p true 0 4 := fun t => c233 h t h16 _x29 h17 h8 h9
  have h21 : ¬ p false 4 6 := fun t => c386 h h10 h5 h1 h18 _x19 t
  have h22 : p false 1 5 := Classical.byContradiction (fun t => c10 h t h19)
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h20)
  have h24 : ¬ p false 2 6 := fun t => c410 h h10 h5 h22 _x19 _x13 t
  have h25 : ¬ p false 1 3 := fun t => c134 h h3 h23 _x13 h1 t h4
  exact c1732 h h12 h25 _x12 h6 h13 h24 h21 h11
theorem c11148 (_x32 : p true 1 6) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x31 : ¬ p true 1 5) (_x40 : p true 4 5) (_x37 : p true 3 4) (_x36 : p true 2 6) (_x33 : p true 2 3) (_x34 : p true 2 4) (_x29 : p true 1 3) : False := by
  have h0 : ¬ p true 0 2 := fun t => c219 h _x25 t _x36 _x32 _x29 _x37
  have h1 : ¬ p true 2 5 := fun t => c807 h _x32 _x29 _x37 _x40 t _x36
  have h2 : ¬ p true 5 6 := fun t => c791 h _x32 _x29 _x33 _x34 _x40 t
  have h3 : ¬ p true 3 5 := fun t => c815 h _x32 _x29 t _x40 _x34 _x36
  have h4 : ¬ p true 0 3 := fun t => c233 h _x25 t _x29 _x32 _x36 _x34
  exact c3178 h h0 _x22 h4 h2 _x33 h3 _x32 _x31 _x34 h1 _x29
end A5.SevenCert
