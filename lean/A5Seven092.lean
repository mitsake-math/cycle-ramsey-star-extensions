import A5Seven091
namespace A5.SevenCert
variable {p : Coloring} (h : Bad p)
include h
theorem c19906 (_x17 : p false 3 5) (_x20 : ¬ p false 4 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h3 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h6 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h7 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h8 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h9 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c19901 h t _x20 _x34 h0 h2 h8 h9 h6 _x30 _x37)
  have h11 : ¬ p false 5 6 := fun t => c19903 h t h10 h4 _x34 h0 h8 h7 h6 h5 _x37
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 2 5 := fun t => c657 h h3 h1 t h12 h4 _x37
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h13)
  have h15 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h16 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h17 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c19905 h t _x17 h11 h10 h4 _x34 h1 h2 h8 h7 h6 h5 _x37)
  have h19 : ¬ p false 1 6 := fun t => c814 h t h18 _x17 h9 h15 h17
  have h20 : ¬ p false 0 4 := fun t => c18938 h h15 h10 h18 t _x17
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c11 h h19 t)
  have h22 : p false 0 1 := Classical.byContradiction (fun t => c19698 h _x20 h0 _x17 h19 h2 t h14 h18 h15 h5)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c4 h h20 t)
  have h24 : ¬ p false 2 3 := fun t => c46 h h10 h22 h5 h15 t _x17
  have h25 : p true 2 3 := Classical.byContradiction (fun t => c12 h h24 t)
  have h26 : ¬ p true 1 3 := fun t => c10802 h h18 h21 h5 h4 h22 h25 _x17 h14 h15 t
  have h27 : ¬ p true 0 5 := fun t => c625 h t h1 h25 _x37 h4 h12
  have h28 : ¬ p true 3 5 := fun t => c629 h h23 h1 h25 t h12 h4
  have h29 : ¬ p true 0 1 := fun t => c189 h h1 t h21 h4 _x37 h25
  exact c19620 h h28 h21 h27 h25 h13 h23 h1 h16 h26 h29 _x30 _x39 _x37
theorem c19907 (_x1 : p false 0 1) (_x17 : ¬ p false 3 5) (_x14 : p false 2 5) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x20 : ¬ p false 4 6) (_x13 : p false 2 4) (_x3 : ¬ p false 0 3) (_x6 : ¬ p false 0 6) (_x19 : p false 4 5) (_x15 : p false 2 6) : False := by
  have h0 : ¬ p true 1 3 := fun t => c6727 h _x17 _x6 t
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h0)
  have h2 : ¬ p false 1 6 := fun t => c418 h _x5 _x1 t _x15 _x13 _x19
  have h3 : ¬ p false 3 4 := fun t => c38 h _x5 _x1 h1 t _x13 _x14
  have h4 : ¬ p false 2 3 := fun t => c34 h _x5 _x1 h1 t _x13 _x19
  exact c1719 h _x3 h4 h3 _x17 _x6 h2 _x20 _x21
theorem c19908 (_x20 : ¬ p false 4 6) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h2 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h7 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h _x20 t)
  have h13 : p false 0 5 := Classical.byContradiction (fun t => c19901 h t _x20 _x34 h2 h4 h6 h8 h9 _x30 _x37)
  have h14 : ¬ p false 5 6 := fun t => c19903 h t h13 h12 _x34 h2 h6 h7 h9 h11 _x37
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c657 h h5 h3 t h15 h12 _x37
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 3 5 := fun t => c19906 h t _x20 _x34 _x30 _x39 _x37
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h18 t)
  have h20 : ¬ p true 1 3 := fun t => c6727 h h18 h6 t
  have h21 : ¬ p false 0 1 := fun t => c19907 h t h18 h17 h14 h13 _x20 h1 h4 h6 h8 h10
  have h22 : p true 0 1 := Classical.byContradiction (fun t => c1 h h21 t)
  have h23 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t h21)
  have h24 : ¬ p true 1 6 := fun t => c547 h h23 h22 t h15 h19 _x37
  have h25 : ¬ p true 2 3 := fun t => c629 h h23 h3 t h19 h15 h12
  exact c1187 h h20 _x30 h0 h24 h25 _x34 h16 h9
theorem c19909 (_x17 : ¬ p false 3 5) (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c19908 h t _x34 _x30 _x39 _x37)
  have h2 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : ¬ p false 0 4 := fun t => c18909 h h1 h0 h3 _x5 t
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c4 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p false 0 1 := fun t => c18907 h h1 h3 _x5 h7 t
  have h9 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h10 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c2 h h10 t)
  have h12 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h13 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h14 : ¬ p true 1 3 := fun t => c6727 h _x17 h12 t
  have h15 : ¬ p false 5 6 := fun t => c19902 h _x17 h4 h8 t h9 h10 h12 h7 h3 h13
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h14)
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c21 h h15 t)
  have h18 : ¬ p false 3 6 := fun t => c818 h h0 h16 t h3 h9 h7
  have h19 : ¬ p false 2 3 := fun t => c798 h h0 h16 t h3 h1 h7
  have h20 : ¬ p true 2 5 := fun t => c655 h h5 h11 t h17 _x39 _x37
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c977 h h8 h10 h4 h12 h19 t _x17 h18)
  have h22 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h20)
  exact c808 h h0 h16 h21 h1 h3 h22
theorem c19910 (_x5 : p false 0 5) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 6 := Classical.byContradiction (fun t => c19908 h t _x34 _x30 _x39 _x37)
  have h2 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h3 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h4 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h4)
  have h6 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h8 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h9 : ¬ p false 0 4 := fun t => c18909 h h1 h0 h7 _x5 t
  have h10 : ¬ p false 0 1 := fun t => c18907 h h1 h7 _x5 h5 t
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c19909 h t _x5 _x34 _x30 _x39 _x37)
  have h12 : ¬ p false 3 6 := fun t => c19022 h h8 t h7 h5 h11
  have h13 : ¬ p false 1 3 := fun t => c19024 h h1 h7 h11 h5 t
  have h14 : ¬ p false 2 3 := fun t => c846 h h0 h8 h1 h7 t h11
  have h15 : ¬ p false 3 4 := fun t => c19018 h h0 h1 h7 h11 t
  exact c980 h h10 h2 h9 h3 h13 h14 h15 h12
theorem c19911 (_x1 : ¬ p false 0 1) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c19908 h t _x34 _x30 _x39 _x37)
  have h4 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c19910 h t _x34 _x30 _x39 _x37
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c798 h h0 h9 t h5 h3 h2
  have h11 : ¬ p false 3 5 := fun t => c19024 h h3 h5 t h2 h9
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h13 : ¬ p false 3 6 := fun t => c818 h h0 h9 t h5 h12 h2
  have h14 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h17 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h18 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h19 : ¬ p false 0 4 := fun t => c17144 h t h9 _x1
  have h20 : p false 3 4 := Classical.byContradiction (fun t => c967 h _x1 h19 h6 h16 h10 t h11 h13)
  have h21 : ¬ p false 5 6 := fun t => c19902 h h11 h19 _x1 t h12 h14 h16 h2 h5 h17
  have h22 : ¬ p false 2 5 := fun t => c808 h h0 h9 h20 h3 h5 t
  have h23 : p true 5 6 := Classical.byContradiction (fun t => c21 h h21 t)
  have h24 : p true 2 5 := Classical.byContradiction (fun t => c14 h h22 t)
  exact c655 h h18 h15 h24 h23 _x39 _x37
theorem c19912 (_x16 : p false 3 4) (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h1)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c19908 h t _x34 _x30 _x39 _x37)
  have h4 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 0 5 := fun t => c19910 h t _x34 _x30 _x39 _x37
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c5 h h6 t)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p false 2 3 := fun t => c798 h h0 h9 t h5 h3 h2
  have h11 : p true 2 3 := Classical.byContradiction (fun t => c12 h h10 t)
  have h12 : ¬ p false 3 5 := fun t => c19024 h h3 h5 t h2 h9
  have h13 : p true 3 5 := Classical.byContradiction (fun t => c17 h h12 t)
  have h14 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h15 : p true 0 2 := Classical.byContradiction (fun t => c2 h h14 t)
  have h16 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h17 : p true 0 3 := Classical.byContradiction (fun t => c3 h h16 t)
  have h18 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h19 : p true 0 6 := Classical.byContradiction (fun t => c6 h h18 t)
  have h20 : ¬ p false 5 6 := fun t => c19052 h h0 t _x39 h19 h5 h9 _x16 h13 h15
  have h21 : ¬ p false 2 5 := fun t => c808 h h0 h9 _x16 h3 h5 t
  have h22 : p true 5 6 := Classical.byContradiction (fun t => c21 h h20 t)
  have h23 : p true 2 5 := Classical.byContradiction (fun t => c14 h h21 t)
  have h24 : ¬ p true 4 6 := fun t => c19867 h h13 h15 _x34 h7 t h22 h19 h4 _x30 _x37
  have h25 : ¬ p true 0 4 := fun t => c715 h h19 t _x37 h11 h23 h22
  exact c19755 h h1 h22 h24 h11 h17 h25 h7 h23 h8 _x34 _x39
theorem c19913 (_x34 : ¬ p true 2 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  have h3 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 2 4 := Classical.byContradiction (fun t => c13 h t _x34)
  have h12 : p false 4 6 := Classical.byContradiction (fun t => c19908 h t _x34 _x30 _x39 _x37)
  have h13 : ¬ p false 0 5 := fun t => c19910 h t _x34 _x30 _x39 _x37
  have h14 : p true 0 5 := Classical.byContradiction (fun t => c5 h h13 t)
  have h15 : ¬ p true 1 3 := fun t => c10284 h h14 t
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h17 : ¬ p false 3 5 := fun t => c19024 h h12 h10 t h8 h16
  have h18 : ¬ p false 2 3 := fun t => c798 h h0 h16 t h10 h12 h8
  have h19 : p true 3 5 := Classical.byContradiction (fun t => c17 h h17 t)
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c19911 h t _x34 _x30 _x39 _x37)
  have h22 : ¬ p false 3 4 := fun t => c19912 h t _x34 _x30 _x39 _x37
  have h23 : p false 0 4 := Classical.byContradiction (fun t => c14702 h h8 h1 t h22 h18 h0 h13 h21 h17 h10 h11 h16)
  have h24 : ¬ p false 5 6 := fun t => c18973 h t h10 h8 h23 h21
  have h25 : ¬ p false 2 5 := fun t => c408 h h23 h21 h0 t h10 h12
  have h26 : p true 5 6 := Classical.byContradiction (fun t => c21 h h24 t)
  have h27 : p true 2 5 := Classical.byContradiction (fun t => c14 h h25 t)
  have h28 : ¬ p true 4 6 := fun t => c19867 h h19 h2 _x34 h14 t h26 h6 h9 _x30 _x37
  have h29 : ¬ p true 0 4 := fun t => c715 h h6 t _x37 h20 h27 h26
  exact c19755 h h7 h26 h28 h20 h4 h29 h14 h27 h15 _x34 _x39
theorem c19914 (_x35 : p true 2 5) (_x38 : p true 3 5) (_x20 : p false 4 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c19913 h t _x30 _x39 _x37)
  have h2 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h3 : p true 0 6 := Classical.byContradiction (fun t => c6 h h2 t)
  have h4 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c733 h h3 t _x35 h1 _x37 _x39
  have h7 : ¬ p true 0 4 := fun t => c711 h h3 t h1 _x35 _x38 _x39
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : p false 0 4 := Classical.byContradiction (fun t => c4 h t h7)
  exact c18909 h _x20 h0 h5 h8 h9
theorem c19915 (_x25 : ¬ p true 0 4) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x15 : p false 2 6) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  exact c18973 h _x21 _x15 _x19 h0 h1
theorem c19916 (_x4 : p false 0 4) (_x21 : p false 5 6) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x15 : p false 2 6) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  exact c18973 h _x21 _x15 _x19 _x4 h0
theorem c19917 (_x8 : p false 1 3) (_x20 : p false 4 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 4 := Classical.byContradiction (fun t => c19913 h t _x30 _x39 _x37)
  have h2 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h2 t)
  have h4 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h6)
  have h8 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h10 : ¬ p false 3 5 := fun t => c19024 h _x20 h9 t h7 _x8
  have h11 : ¬ p false 2 3 := fun t => c798 h h0 _x8 t h9 _x20 h7
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c17 h h10 t)
  have h13 : ¬ p true 5 6 := fun t => c635 h h5 h3 h1 _x37 h12 t
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h13)
  have h15 : ¬ p false 3 4 := fun t => c18989 h h14 t h7 h9 _x8
  have h16 : ¬ p true 2 5 := fun t => c19914 h t h12 _x20 _x30 _x39 _x37
  have h17 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h16)
  have h18 : ¬ p false 3 6 := fun t => c18956 h _x20 t _x8 h7 h17
  have h19 : ¬ p false 0 4 := fun t => c19916 h t h14 _x8 h7 h9
  have h20 : p false 0 5 := Classical.byContradiction (fun t => c962 h h2 h19 t h4 h11 h15 h10 h18)
  have h21 : p false 0 1 := Classical.byContradiction (fun t => c977 h t h2 h19 h4 h11 h15 h10 h18)
  exact c18907 h _x20 h9 h20 h7 h21
theorem c19918 (_x20 : p false 4 6) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h2 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h3 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h5 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h8 : ¬ p false 1 3 := fun t => c19917 h t _x20 _x30 _x39 _x37
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h9
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c6727 h t h2 h9)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h13 : ¬ p false 3 6 := fun t => c19022 h h7 t h6 h4 h11
  have h14 : ¬ p false 2 3 := fun t => c846 h h0 h7 _x20 h6 t h11
  have h15 : ¬ p false 3 4 := fun t => c19018 h h0 _x20 h6 h11 t
  have h16 : ¬ p false 0 4 := fun t => c18909 h _x20 h0 h6 h12 t
  have h17 : ¬ p false 0 1 := fun t => c18907 h _x20 h6 h12 h4 t
  exact c980 h h17 h1 h16 h2 h8 h14 h15 h13
theorem c19919 (_x26 : ¬ p true 0 5) (_x33 : p true 2 3) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19913 h t _x30 _x39 _x37)
  have h3 : ¬ p true 1 6 := fun t => c185 h h1 _x22 t _x39 _x37 h2
  have h4 : ¬ p false 4 6 := fun t => c19918 h t _x30 _x39 _x37
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p true 1 3 := fun t => c165 h h1 _x22 t _x39 h5 h2
  have h7 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 1 2 := fun t => c147 h h8 _x22 t h2 _x37 _x39
  have h10 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c19712 h _x26 h3 h9 h10 _x33 _x25 h5 t h1 h6 _x30 _x39 _x37)
  have h12 : ¬ p true 5 6 := fun t => c635 h h8 h1 h2 _x37 h11 t
  have h13 : ¬ p true 2 5 := fun t => c647 h h8 h1 t h11 _x37 h5
  exact c1339 h h9 h6 _x30 h3 _x26 h13 h10 h12
theorem c19920 (_x33 : p true 2 3) (_x22 : p true 0 1) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 4 := Classical.byContradiction (fun t => c19913 h t _x30 _x39 _x37)
  have h1 : ¬ p false 4 6 := fun t => c19918 h t _x30 _x39 _x37
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c165 h h4 _x22 t _x39 h2 h0
  have h6 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h7 : p true 0 6 := Classical.byContradiction (fun t => c6 h h6 t)
  have h8 : ¬ p true 1 2 := fun t => c147 h h7 _x22 t h0 _x37 _x39
  have h9 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h10 : p true 0 5 := Classical.byContradiction (fun t => c19919 h t _x33 _x22 _x25 _x30 _x39 _x37)
  have h11 : ¬ p true 2 5 := fun t => c733 h h7 h10 t h0 _x37 _x39
  have h12 : ¬ p true 3 5 := fun t => c735 h h7 h10 t _x33 h0 h2
  exact c16735 h _x33 h12 h9 _x30 h11 h8 _x37 h4 h10 h2 h5 _x22
theorem c19921 (_x22 : p true 0 1) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c19918 h t _x30 _x39 _x37
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19913 h t _x30 _x39 _x37)
  have h3 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h9)
  have h11 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h12 : ¬ p true 1 3 := fun t => c165 h h4 _x22 t _x39 h1 h2
  have h13 : ¬ p true 1 6 := fun t => c185 h h4 _x22 t _x39 _x37 h2
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : ¬ p true 2 3 := fun t => c19920 h t _x22 _x25 _x30 _x39 _x37
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h16)
  have h18 : ¬ p false 5 6 := fun t => c800 h h11 h14 h17 h10 t h8
  have h19 : ¬ p false 3 5 := fun t => c844 h h15 h11 h8 t h17 h10
  have h20 : p true 5 6 := Classical.byContradiction (fun t => c21 h h18 t)
  have h21 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  exact c635 h h6 h4 h2 _x37 h21 h20
theorem c19922 (_x42 : p true 5 6) (_x22 : ¬ p true 0 1) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c19918 h t _x30 _x39 _x37
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19913 h t _x30 _x39 _x37)
  have h3 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h10 : ¬ p true 2 5 := fun t => c683 h h8 h6 _x37 h2 t _x42
  have h11 : ¬ p true 0 5 := fun t => c637 h t h4 h2 _x37 _x39 _x42
  exact c19565 h h1 h10 h9 h11 _x42 h4 h5 _x22 h2 _x30 _x37
theorem c19923 (_x12 : p false 2 3) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x34 : p true 2 4) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x15 : p false 2 6) (_x30 : ¬ p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c19 h t _x40)
  have h2 : p false 1 4 := Classical.byContradiction (fun t => c9 h t _x30)
  have h3 : ¬ p false 1 3 := fun t => c800 h h2 t _x12 _x15 h0 h1
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : ¬ p true 1 6 := fun t => c215 h _x27 _x23 _x34 _x37 h4 t
  have h7 : ¬ p true 1 2 := fun t => c191 h _x27 _x23 t h4 _x37 _x41
  have h8 : ¬ p true 3 5 := fun t => c5792 h _x12 h4 t _x23
  exact c1348 h _x22 h7 _x30 h6 h5 h8 _x40 _x42
theorem c19924 (_x29 : p true 1 3) (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 1 := fun t => c19921 h t _x25 _x30 _x39 _x37
  have h1 : ¬ p false 4 6 := fun t => c19918 h t _x30 _x39 _x37
  have h2 : p true 4 6 := Classical.byContradiction (fun t => c20 h h1 t)
  have h3 : p true 2 4 := Classical.byContradiction (fun t => c19913 h t _x30 _x39 _x37)
  have h4 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c2 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h9 : p true 0 6 := Classical.byContradiction (fun t => c6 h h8 t)
  have h10 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h11 : ¬ p true 1 6 := fun t => c215 h h9 h5 h3 _x37 _x29 t
  have h12 : ¬ p true 1 2 := fun t => c191 h h9 h5 t _x29 _x37 h2
  exact c11759 h _x30 h12 _x26 _x25 h0 h11 h5 h7 _x39 h2 h10 h3
theorem c19925 (_x32 : ¬ p true 1 6) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x27 : p true 0 6) (_x40 : ¬ p true 4 5) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1344 h _x22 _x29 _x30 _x32 _x26 t _x40 _x42)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1343 h _x22 _x29 _x30 _x32 _x26 t _x40 _x42)
  exact c711 h _x27 _x25 _x34 h0 h1 _x39
theorem c19926 (_x26 : ¬ p true 0 5) (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 0 1 := fun t => c19921 h t _x25 _x30 _x39 _x37
  have h1 : ¬ p true 5 6 := fun t => c19922 h t h0 _x30 _x39 _x37
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19913 h t _x30 _x39 _x37)
  have h3 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h6 : p true 0 6 := Classical.byContradiction (fun t => c6 h h5 t)
  have h7 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h8 : ¬ p true 1 3 := fun t => c19924 h t _x26 _x25 _x30 _x39 _x37
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c19925 h t h8 _x26 h1 h0 _x25 h2 h6 h7 _x30 _x39)
  have h10 : ¬ p true 1 2 := fun t => c245 h h6 h4 _x37 h2 t h9
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c1359 h h0 h10 h8 _x30 _x26 t h7 h1)
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c1358 h h0 h10 h8 _x30 _x26 t h7 h1)
  exact c711 h h6 _x25 h2 h11 h12 _x39
theorem c19927 (_x25 : p true 0 4) (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 4 6 := fun t => c19918 h t _x30 _x39 _x37
  have h1 : p true 4 6 := Classical.byContradiction (fun t => c20 h h0 t)
  have h2 : p true 2 4 := Classical.byContradiction (fun t => c19913 h t _x30 _x39 _x37)
  have h3 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h4 : p true 0 2 := Classical.byContradiction (fun t => c2 h h3 t)
  have h5 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h8 : p true 0 6 := Classical.byContradiction (fun t => c6 h h7 t)
  have h9 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h10 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h11 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h12 : ¬ p true 0 1 := fun t => c19921 h t _x25 _x30 _x39 _x37
  have h13 : ¬ p true 5 6 := fun t => c19922 h t h12 _x30 _x39 _x37
  have h14 : ¬ p false 2 3 := fun t => c19923 h t h13 h12 h1 h2 h4 h8 h9 h11 _x30 _x37
  have h15 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c19926 h t _x25 _x30 _x39 _x37)
  have h17 : ¬ p true 1 3 := fun t => c10284 h h16 t
  have h18 : ¬ p true 2 5 := fun t => c733 h h8 h16 t h2 _x37 _x39
  have h19 : ¬ p true 3 5 := fun t => c735 h h8 h16 t h15 h2 h1
  have h20 : p true 1 6 := Classical.byContradiction (fun t => c12646 h h2 h13 h17 _x30 h6 h19 h12 t _x39 h15 h4 h1)
  have h21 : p true 1 2 := Classical.byContradiction (fun t => c1357 h h12 t h17 _x30 h18 h19 h9 h13)
  exact c245 h h8 h6 _x37 h2 h21 h20
theorem c19928 (_x30 : ¬ p true 1 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 6 := fun t => c19777 h t _x30 _x37 _x39
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h0)
  have h2 : ¬ p true 4 5 := fun t => c19856 h t _x30 _x39 _x37
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h2)
  have h4 : ¬ p false 0 6 := fun t => c19865 h t _x30 _x39 _x37
  have h5 : p true 0 6 := Classical.byContradiction (fun t => c6 h h4 t)
  have h6 : ¬ p false 0 3 := fun t => c19878 h t _x30 _x39 _x37
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p false 0 2 := fun t => c19899 h t _x30 _x39 _x37
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : p true 2 4 := Classical.byContradiction (fun t => c19913 h t _x30 _x39 _x37)
  have h11 : ¬ p false 4 6 := fun t => c19918 h t _x30 _x39 _x37
  have h12 : p true 4 6 := Classical.byContradiction (fun t => c20 h h11 t)
  have h13 : ¬ p true 0 4 := fun t => c19927 h t _x30 _x39 _x37
  have h14 : ¬ p false 5 6 := fun t => c19915 h h13 t h3 h1
  have h15 : p true 5 6 := Classical.byContradiction (fun t => c21 h h14 t)
  have h16 : ¬ p true 2 5 := fun t => c683 h h5 h7 _x37 h10 t h15
  have h17 : ¬ p true 0 5 := fun t => c637 h t h9 h10 _x37 _x39 h15
  have h18 : ¬ p true 3 5 := fun t => c635 h h5 h9 h10 _x37 t h15
  have h19 : p true 0 1 := Classical.byContradiction (fun t => c19922 h h15 t _x30 _x39 _x37)
  have h20 : ¬ p true 1 2 := fun t => c147 h h5 h19 t h10 _x37 _x39
  have h21 : ¬ p true 1 3 := fun t => c165 h h9 h19 t _x39 h12 h10
  have h22 : ¬ p true 1 6 := fun t => c185 h h9 h19 t _x39 _x37 h10
  exact c1341 h h20 h21 _x30 h22 h17 h16 h18 h2
theorem c19929 (_x19 : p false 4 5) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 2 3 := fun t => c167 h _x27 _x22 h1 _x34 t _x39
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : ¬ p false 0 3 := fun t => c19012 h h0 t h3 h5 _x19
  have h7 : ¬ p false 3 5 := fun t => c18899 h h3 h5 h4 t _x19
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h10 : ¬ p true 2 6 := fun t => c169 h h8 _x22 h1 _x34 t _x39
  have h11 : ¬ p true 5 6 := fun t => c515 h _x27 _x22 h1 _x37 h9 t
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  exact c19915 h _x25 h13 _x19 h12
theorem c19930 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : p true 0 2 := Classical.byContradiction (fun t => c1555 h t _x28 _x33 _x36 _x26 h0 _x38 _x42)
  have h6 : ¬ p false 1 6 := fun t => c298 h h1 _x1 t h4 h3 h2
  have h7 : ¬ p true 1 6 := fun t => c185 h h5 _x22 t _x39 _x37 _x34
  exact c11 h h6 h7
theorem c19931 (_x36 : p true 2 6) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p true 0 2 := fun t => c173 h t _x22 h0 _x37 _x39 _x36
  have h2 : ¬ p true 0 3 := fun t => c169 h t _x22 h0 _x34 _x36 _x39
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h2)
  exact c17407 h _x25 h4 h3
theorem c19932 (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x19 : ¬ p false 4 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h4 : ¬ p true 2 6 := fun t => c19931 h t _x22 _x25 _x34 _x39 _x37
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h6 : ¬ p false 0 6 := fun t => c290 h t h3 h0 h1 h2 h5
  have h7 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h8 : ¬ p false 2 4 := fun t => c62 h h7 h3 h0 h1 h2 t
  have h9 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h12 : ¬ p false 3 4 := fun t => c18927 h h0 t h2 h11 h7
  have h13 : ¬ p false 1 4 := fun t => c18926 h h2 h7 t h11 h1
  have h14 : p true 5 6 := Classical.byContradiction (fun t => c19930 h h4 t _x26 _x38 _x28 _x33 _x22 h3 _x34 _x39 _x37)
  have h15 : ¬ p false 3 6 := fun t => c18908 h t h5 h1 h11 h3
  have h16 : ¬ p false 1 6 := fun t => c298 h h11 h3 t h5 h2 h1
  have h17 : ¬ p true 0 3 := fun t => c521 h t _x22 h10 h9 h14 _x39
  have h18 : p false 5 6 := Classical.byContradiction (fun t => c1814 h h13 h8 h12 _x19 h6 h16 h15 t)
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  exact c18985 h h18 h19 h3 h5 h1
theorem c19933 (_x22 : p true 0 1) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p true 2 3 := fun t => c167 h _x27 _x22 h3 _x34 t _x39
  have h5 : ¬ p true 1 2 := fun t => c147 h _x27 _x22 t _x34 _x37 _x39
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  have h7 : ¬ p false 4 5 := fun t => c19929 h t _x22 _x25 _x27 _x34 _x39 _x37
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h h7 t)
  have h9 : ¬ p true 3 5 := fun t => c519 h _x27 _x22 h3 h8 t _x39
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h11 : ¬ p false 2 4 := fun t => c62 h h2 h1 h0 h10 h6 t
  have h12 : ¬ p true 2 6 := fun t => c19931 h t _x22 _x25 _x34 _x39 _x37
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 0 6 := fun t => c290 h t h1 h0 h10 h6 h13
  have h15 : p true 0 5 := Classical.byContradiction (fun t => c19932 h t h9 h7 h5 h4 _x22 _x25 _x34 _x39 _x37)
  have h16 : ¬ p true 1 6 := fun t => c539 h h15 _x22 t _x39 _x37 h8
  have h17 : ¬ p true 2 5 := fun t => c733 h _x27 h15 t _x34 _x37 _x39
  have h18 : ¬ p true 5 6 := fun t => c517 h h15 _x22 h3 _x37 _x39 t
  have h19 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h16)
  have h20 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h17)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h18)
  have h22 : ¬ p false 0 3 := fun t => c300 h t h1 h19 h13 h20 h10
  have h23 : ¬ p false 0 2 := fun t => c308 h t h1 h19 h21 h10 h6
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c19109 h h20 h0 h7 h11 h10 h19 h22 t h23 h21 h6 h14)
  exact c298 h h24 h1 h19 h13 h6 h10
theorem c19934 (_x26 : p true 0 5) (_x13 : ¬ p false 2 4) (_x19 : ¬ p false 4 5) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 3 := fun t => c18985 h _x21 t _x1 _x15 _x17
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h1 t)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h6 : ¬ p true 2 5 := fun t => c733 h _x27 _x26 t _x34 _x37 _x39
  have h7 : ¬ p true 2 3 := fun t => c739 h _x27 _x26 h3 _x34 t _x39
  have h8 : ¬ p true 1 6 := fun t => c579 h _x26 h2 _x39 t h4 h3
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h5)
  have h10 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h6)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h13 : ¬ p false 0 2 := fun t => c280 h t _x1 h9 _x17 _x21 _x15
  have h14 : ¬ p false 0 6 := fun t => c278 h t _x1 h9 _x17 h10 _x15
  have h15 : ¬ p false 0 5 := fun t => c276 h t _x1 h9 h11 _x15 _x21
  exact c19109 h h10 h0 _x19 _x13 _x17 h12 h1 h15 h13 _x21 h11 h14
theorem c19935 (_x33 : ¬ p true 2 3) (_x41 : p true 4 6) (_x26 : ¬ p true 0 5) (_x36 : ¬ p true 2 6) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h5 : ¬ p false 0 3 := fun t => c18985 h h3 t _x1 h4 h2
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h7 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h8 : ¬ p false 1 3 := fun t => c276 h h1 _x1 t h7 h4 h3
  have h9 : p true 1 3 := Classical.byContradiction (fun t => c8 h h8 t)
  have h10 : ¬ p true 1 2 := fun t => c227 h _x27 h6 h9 t _x34 _x41
  have h11 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 _x30 h9 _x39
  exact c1555 h h11 h10 _x33 _x36 _x26 h0 _x38 _x42
theorem c19936 (_x36 : ¬ p true 2 6) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p true 0 1 := fun t => c19933 h t _x25 _x27 _x34 _x39 _x37
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h5 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : ¬ p false 4 5 := fun t => c19915 h _x25 h2 t h7
  have h9 : ¬ p false 2 4 := fun t => c414 h h5 h4 h0 h2 h7 t
  have h10 : ¬ p false 0 3 := fun t => c18985 h h2 t h4 h7 h1
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h8 t)
  have h12 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h13 : ¬ p true 0 5 := fun t => c19934 h t h9 h8 h7 h1 h2 h4 _x27 _x34 _x39 _x37
  have h14 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h15 : ¬ p false 4 6 := fun t => c18909 h t h0 h7 h14 h5
  have h16 : ¬ p false 3 6 := fun t => c18908 h t h7 h1 h14 h4
  have h17 : ¬ p false 1 4 := fun t => c18913 h h2 h7 h14 h5 t
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c19935 h t h18 h13 _x36 _x38 _x42 h4 _x27 _x34 h6 _x39)
  have h20 : ¬ p true 1 6 := fun t => c239 h _x27 h12 h19 _x34 h6 t
  have h21 : ¬ p true 2 5 := fun t => c675 h _x27 h12 h19 t h11 h18
  have h22 : ¬ p true 1 2 := fun t => c235 h _x27 h12 h19 t h6 h18
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h20)
  have h24 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h21)
  have h25 : p true 1 3 := Classical.byContradiction (fun t => c1355 h h3 h22 t h20 h13 h21 _x38 _x42)
  have h26 : ¬ p false 2 3 := fun t => c298 h h14 h4 h23 h7 t h1
  have h27 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 h6 h25 _x39
  have h28 : p false 1 3 := Classical.byContradiction (fun t => c8534 h h17 h8 t h16 h9 h24 h26 h7 h4 h10 h0)
  have h29 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h27)
  exact c280 h h29 h4 h28 h1 h2 h7
theorem c19938 (_x24 : p true 0 3) (_x40 : p true 4 5) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 2 := fun t => c243 h _x27 _x24 _x37 _x30 t _x36
  have h1 : ¬ p true 2 5 := fun t => c687 h _x27 _x24 _x37 _x40 t _x36
  have h2 : ¬ p true 1 3 := fun t => c231 h _x27 _x24 t _x30 _x34 _x36
  have h3 : ¬ p true 1 6 := fun t => c239 h _x27 _x24 _x33 _x34 _x30 t
  exact c1355 h _x22 h0 h2 h3 _x26 h1 _x38 _x42
theorem c19939 (_x40 : p true 4 5) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c19936 h t _x38 _x42 _x25 _x27 _x34 _x39 _x37)
  have h1 : ¬ p true 0 1 := fun t => c19933 h t _x25 _x27 _x34 _x39 _x37
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p true 0 3 := fun t => c19938 h t _x40 _x33 _x26 h0 _x38 _x42 h1 _x27 _x34 h2 _x37
  have h4 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h3)
  have h5 : ¬ p false 0 2 := fun t => c17407 h _x25 h4 t
  have h6 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h7 : ¬ p true 1 3 := fun t => c211 h _x27 h6 _x34 h2 t _x39
  have h8 : ¬ p true 1 2 := fun t => c195 h _x27 h6 t h2 _x37 _x39
  have h9 : ¬ p true 2 5 := fun t => c651 h _x27 h6 t _x40 _x37 _x39
  have h10 : ¬ p true 1 6 := fun t => c207 h _x27 h6 _x33 _x37 h2 t
  exact c1355 h h1 h8 h7 h10 _x26 h9 _x38 _x42
theorem c19940 (_x23 : p true 0 2) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p true 1 3 := fun t => c211 h _x27 _x23 _x34 h0 t _x39
  have h2 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h0 _x37 _x39
  have h3 : ¬ p true 1 6 := fun t => c207 h _x27 _x23 _x33 _x37 h0 t
  exact c1353 h _x22 h2 h1 h3 _x26 _x38 _x40 _x42
theorem c19941 (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : ¬ p true 0 1 := fun t => c19933 h t _x25 _x27 _x34 _x39 _x37
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 4 5 := fun t => c19939 h t _x33 _x26 _x38 _x42 _x25 _x27 _x34 _x39 _x37
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p true 0 2 := fun t => c19940 h t h5 _x33 _x26 _x38 _x42 h2 _x27 _x34 _x39 _x37
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p true 1 6 := fun t => c3358 h _x25 h7 h2 _x33 h5 h0 h4 _x38 _x42 t _x34
  have h10 : ¬ p false 1 6 := fun t => c18972 h h3 h1 t h8 h6
  exact c11 h h10 h9
theorem c19942 (_x32 : ¬ p true 1 6) (_x40 : p true 4 5) (_x12 : p false 2 3) (_x26 : ¬ p true 0 5) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h3 : ¬ p false 0 3 := fun t => c18920 h h1 t h2 _x12 h0
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h3 t)
  have h5 : ¬ p true 1 3 := fun t => c18613 h h3 _x30 _x36 t _x34
  have h6 : ¬ p true 1 2 := fun t => c243 h _x27 h4 _x37 _x30 t _x36
  have h7 : ¬ p true 2 5 := fun t => c687 h _x27 h4 _x37 _x40 t _x36
  exact c1355 h _x22 h6 h5 _x32 _x26 h7 _x38 _x42
theorem c19943 (_x11 : p false 1 6) (_x32 : p true 1 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p false 0 3 := fun t => c18920 h _x21 t _x11 _x12 _x5
  have h1 : ¬ p false 0 2 := fun t => c308 h t _x1 _x11 _x21 _x17 _x12
  have h2 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c2 h h1 t)
  exact c213 h h2 h3 _x34 _x30 _x32 _x39
theorem c19944 (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 2 6 := Classical.byContradiction (fun t => c19936 h t _x38 _x42 _x25 _x27 _x34 _x39 _x37)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : ¬ p true 0 1 := fun t => c19933 h t _x25 _x27 _x34 _x39 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h6 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h9 : ¬ p true 2 3 := fun t => c19941 h t _x26 _x38 _x42 _x25 _x27 _x34 _x39 _x37
  have h10 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h9)
  have h11 : ¬ p false 0 6 := fun t => c18975 h t h3 h10 h2 h5
  have h12 : ¬ p false 4 5 := fun t => c18899 h h10 h6 h5 h2 t
  have h13 : ¬ p false 2 4 := fun t => c62 h h6 h5 h0 h2 h10 t
  have h14 : ¬ p false 3 4 := fun t => c18927 h h0 t h10 h8 h6
  have h15 : ¬ p false 1 4 := fun t => c18926 h h10 h6 t h8 h2
  have h16 : ¬ p false 3 6 := fun t => c18897 h t h3 h5 h10 h8
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h12 t)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c19942 h t h17 h10 _x26 h1 _x38 _x42 h4 _x27 _x34 h7 _x37)
  have h19 : ¬ p false 1 6 := fun t => c19943 h t h18 h10 h8 h2 h3 h5 _x34 h7 _x39
  have h20 : p false 2 6 := Classical.byContradiction (fun t => c1816 h h15 h13 h14 h12 h11 h19 t h16)
  have h21 : ¬ p false 0 3 := fun t => c18985 h h3 t h5 h20 h2
  have h22 : ¬ p false 1 3 := fun t => c276 h h8 h5 t h10 h20 h3
  have h23 : ¬ p true 1 3 := fun t => c18613 h h21 h7 h1 t _x34
  exact c8 h h22 h23
theorem c19945 (_x40 : p true 4 5) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x36 : p true 2 6) (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x22 : ¬ p true 0 1) (_x25 : ¬ p true 0 4) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 0 3 := fun t => c699 h _x26 t _x39 _x36 _x34 _x40
  have h2 : ¬ p true 0 2 := fun t => c659 h _x26 t _x36 _x39 _x37 _x40
  exact c1110 h _x22 h2 h1 _x25 h0 _x35 _x38 _x42
theorem c19946 (_x38 : ¬ p true 3 5) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : ¬ p true 0 1 := fun t => c19933 h t _x25 _x27 _x34 _x39 _x37
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h6 : p true 2 6 := Classical.byContradiction (fun t => c19936 h t _x38 _x42 _x25 _x27 _x34 _x39 _x37)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c19944 h t _x38 _x42 _x25 _x27 _x34 _x39 _x37)
  have h8 : ¬ p true 1 3 := fun t => c10284 h h7 t
  have h9 : ¬ p true 2 5 := fun t => c733 h _x27 h7 t _x34 _x37 _x39
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h11 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h9)
  have h12 : ¬ p false 4 6 := fun t => c508 h h3 h2 h10 h5 h0 t
  have h13 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c19945 h t h9 h7 h6 _x38 _x42 h1 _x25 _x34 _x39 _x37
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h14)
  have h16 : ¬ p false 2 3 := fun t => c18899 h t h3 h2 h5 h15
  have h17 : ¬ p false 0 2 := fun t => c18992 h h3 h5 h10 h15 t
  have h18 : ¬ p false 0 3 := fun t => c19010 h t h3 h10 h11 h15
  have h19 : p true 2 3 := Classical.byContradiction (fun t => c12 h h16 t)
  have h20 : p true 0 2 := Classical.byContradiction (fun t => c2 h h17 t)
  have h21 : p true 0 3 := Classical.byContradiction (fun t => c3 h h18 t)
  have h22 : ¬ p true 1 2 := fun t => c235 h _x27 h21 h19 t h4 h13
  have h23 : ¬ p true 1 6 := fun t => c207 h _x27 h20 h19 _x37 h4 t
  exact c1352 h h1 h22 h8 h23 h9 _x38 h14 _x42
theorem c19947 (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c19946 h t _x42 _x25 _x27 _x34 _x39 _x37)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p true 0 1 := fun t => c19933 h t _x25 _x27 _x34 _x39 _x37
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h6 : ¬ p true 2 6 := fun t => c737 h _x27 _x26 h1 _x37 _x34 t
  have h7 : ¬ p true 2 5 := fun t => c733 h _x27 _x26 t _x34 _x37 _x39
  have h8 : ¬ p true 1 6 := fun t => c617 h _x27 _x26 h1 _x37 h4 t
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h6)
  have h10 : ¬ p false 4 5 := fun t => c19915 h _x25 h2 t h9
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c19 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 h11 h1 _x39
  have h13 : ¬ p true 2 3 := fun t => c739 h _x27 _x26 h11 _x34 t _x39
  exact c1199 h h3 h5 h0 h8 h12 h13 h7 h6
theorem c19949 (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x21 : p false 5 6) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 1 3 := fun t => c280 h _x2 _x1 t _x17 _x21 _x15
  have h1 : ¬ p false 2 3 := fun t => c298 h _x5 _x1 _x11 _x15 t _x17
  have h2 : ¬ p false 3 6 := fun t => c304 h _x2 _x1 _x11 t _x17 _x14
  exact c1627 h _x3 h0 h1 h2 _x9 _x13 _x19 _x20
theorem c19950 (_x9 : ¬ p false 1 4) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x14 : p false 2 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x20 : ¬ p false 4 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x21 : p false 5 6) : False := by
  have h0 : ¬ p false 3 5 := fun t => c19949 h t _x9 _x19 _x13 _x14 _x15 _x11 _x20 _x3 _x2 _x5 _x21 _x1
  have h1 : ¬ p true 1 3 := fun t => c13058 h _x9 _x13 t h0
  have h2 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h1)
  have h3 : ¬ p false 3 6 := fun t => c282 h _x5 _x1 h2 t _x15 _x14
  have h4 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t h2 _x11 _x21
  exact c1617 h _x3 h4 h0 h3 _x9 _x13 _x19 _x20
theorem c19951 (_x40 : p true 4 5) (_x5 : p false 0 5) (_x38 : p true 3 5) (_x21 : p false 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h2 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h3 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 _x40 _x38 _x39
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c17407 h _x25 t h4
  have h6 : ¬ p false 4 6 := fun t => c18971 h h0 t h2 _x21 h4
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h5 t)
  have h8 : p true 4 6 := Classical.byContradiction (fun t => c20 h h6 t)
  have h9 : ¬ p true 1 6 := fun t => c575 h _x27 h7 _x38 _x40 _x30 t
  have h10 : ¬ p true 2 6 := fun t => c695 h _x27 h7 _x38 _x40 _x34 t
  have h11 : ¬ p true 2 5 := fun t => c691 h _x27 h7 _x38 t _x34 h8
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h14 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h11)
  have h15 : ¬ p false 2 4 := fun t => c426 h h2 h1 h12 _x21 h14 t
  have h16 : ¬ p false 4 5 := fun t => c460 h h2 h4 h13 h12 h0 t
  have h17 : ¬ p false 1 4 := fun t => c472 h _x5 h2 t h12 h13 h14
  exact c19950 h h17 h16 h1 h15 h14 h13 h12 h6 h5 h4 _x5 _x21
theorem c19952 (_x23 : p true 0 2) (_x14 : p false 2 5) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h3 : ¬ p false 4 6 := fun t => c18903 h t h2 h1 h0 _x14
  have h4 : p true 4 6 := Classical.byContradiction (fun t => c20 h h3 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : p true 3 5 := Classical.byContradiction (fun t => c19946 h t _x42 _x25 _x27 _x34 _x39 _x37)
  have h7 : ¬ p true 0 5 := fun t => c19947 h t _x42 _x25 _x27 _x34 _x39 _x37
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : ¬ p true 4 5 := fun t => c19951 h t h8 h6 h2 _x25 _x27 _x34 h5 _x39
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h9)
  have h11 : ¬ p true 0 1 := fun t => c19933 h t _x25 _x27 _x34 _x39 _x37
  have h12 : ¬ p true 1 3 := fun t => c211 h _x27 _x23 _x34 h5 t _x39
  have h13 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h5 _x37 _x39
  have h14 : ¬ p true 2 5 := fun t => c647 h _x27 _x23 t h6 _x37 h4
  have h15 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h16 : p true 1 6 := Classical.byContradiction (fun t => c1354 h h11 h13 h12 t h7 h14 h9 _x42)
  have h17 : ¬ p false 2 3 := fun t => c36 h h0 h1 h15 t _x14 h10
  have h18 : ¬ p true 2 3 := fun t => c207 h _x27 _x23 t _x37 h5 h16
  exact c12 h h17 h18
theorem c19953 (_x14 : p false 2 5) (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : p true 3 5 := Classical.byContradiction (fun t => c19946 h t _x42 _x25 _x27 _x34 _x39 _x37)
  have h3 : ¬ p true 0 5 := fun t => c19947 h t _x42 _x25 _x27 _x34 _x39 _x37
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p true 4 5 := fun t => c19951 h t h4 h2 h0 _x25 _x27 _x34 h1 _x39
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h5)
  have h7 : ¬ p false 2 6 := fun t => c19915 h _x25 h0 h6 t
  have h8 : p true 2 6 := Classical.byContradiction (fun t => c15 h h7 t)
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h10 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h11 : ¬ p true 0 2 := fun t => c19952 h t _x14 _x42 _x25 _x27 _x34 _x39 _x37
  have h12 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h11)
  have h13 : ¬ p false 0 3 := fun t => c17407 h _x25 t h12
  have h14 : ¬ p false 1 6 := fun t => c18972 h h10 h0 t h12 h6
  have h15 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h16 : ¬ p true 1 3 := fun t => c18613 h h13 h1 h8 t _x34
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h18 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h16)
  have h19 : ¬ p true 2 3 := fun t => c239 h _x27 h15 t _x34 h1 h17
  have h20 : ¬ p false 2 3 := fun t => c36 h h10 h9 h18 t _x14 h6
  exact c12 h h20 h19
theorem c19954 (_x42 : ¬ p true 5 6) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h4 : p true 3 5 := Classical.byContradiction (fun t => c19946 h t _x42 _x25 _x27 _x34 _x39 _x37)
  have h5 : ¬ p true 0 5 := fun t => c19947 h t _x42 _x25 _x27 _x34 _x39 _x37
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : ¬ p true 4 5 := fun t => c19951 h t h6 h4 h3 _x25 _x27 _x34 h2 _x39
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h7)
  have h9 : ¬ p false 2 6 := fun t => c19915 h _x25 h3 h8 t
  have h10 : ¬ p false 2 5 := fun t => c19953 h t _x42 _x25 _x27 _x34 _x39 _x37
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c14 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c831 h t h2 _x34 h11 h4 _x39
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c18929 h h3 t h6 h13 h1
  have h15 : ¬ p false 0 2 := fun t => c18972 h h1 h3 h13 t h8
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c2 h h15 t)
  have h17 : ¬ p true 1 3 := fun t => c211 h _x27 h16 _x34 h2 t _x39
  have h18 : ¬ p true 4 6 := fun t => c647 h _x27 h16 h11 h4 _x37 t
  have h19 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h17)
  have h20 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h18)
  have h21 : ¬ p false 3 4 := fun t => c504 h h6 h0 h19 t h20 h3
  have h22 : ¬ p false 3 6 := fun t => c512 h h1 h0 h19 t h3 h8
  have h23 : ¬ p false 0 3 := fun t => c560 h h1 t h19 h13 h3 h8
  have h24 : ¬ p false 3 5 := fun t => c508 h h1 h0 h19 t h3 h20
  exact c1418 h h15 h14 h10 h9 h23 h21 h24 h22
theorem c19955 (_x14 : ¬ p false 2 5) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c19954 h t _x25 _x27 _x34 _x39 _x37)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h3 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h _x14 t)
  have h6 : ¬ p true 0 3 := fun t => c683 h _x27 t _x37 _x34 h5 h1
  have h7 : ¬ p true 0 5 := fun t => c733 h _x27 t h5 _x34 _x37 _x39
  have h8 : ¬ p true 1 3 := fun t => c825 h h4 t _x39 h1 h5 _x34
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h6)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h11 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h12 : ¬ p false 0 2 := fun t => c17407 h _x25 h9 t
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h12 t)
  have h14 : ¬ p true 3 5 := fun t => c635 h _x27 h13 _x34 _x37 t h1
  have h15 : ¬ p true 4 5 := fun t => c651 h _x27 h13 h5 t _x37 _x39
  have h16 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h17 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h18 : ¬ p false 2 3 := fun t => c18899 h t h3 h2 h16 h17
  have h19 : ¬ p false 2 4 := fun t => c18938 h t h10 h11 h3 h16
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h18 t)
  have h21 : ¬ p true 1 6 := fun t => c835 h t h4 _x37 h20 h5 h1
  have h22 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h21)
  have h23 : ¬ p false 4 6 := fun t => c544 h h9 h2 h22 t h17 h16
  have h24 : p false 0 6 := Classical.byContradiction (fun t => c16306 h h9 h18 t h12 h17 h23 h19 h22 h0 h11 _x14 h3)
  exact c604 h h24 h3 h17 h16 h11 h22
theorem c19956 (_x23 : p true 0 2) (_x19 : p false 4 5) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 2 5 := Classical.byContradiction (fun t => c19955 h t _x25 _x27 _x34 _x39 _x37)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c19954 h t _x25 _x27 _x34 _x39 _x37)
  have h2 : ¬ p true 0 1 := fun t => c19933 h t _x25 _x27 _x34 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p true 1 3 := fun t => c211 h _x27 _x23 _x34 h5 t _x39
  have h7 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h5 _x37 _x39
  have h8 : ¬ p true 3 5 := fun t => c635 h _x27 _x23 _x34 _x37 t h1
  have h9 : ¬ p true 0 5 := fun t => c637 h t _x23 _x34 _x37 _x39 h1
  have h10 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h11 : ¬ p false 2 3 := fun t => c36 h h4 h3 h10 t h0 _x19
  have h12 : ¬ p false 0 3 := fun t => c19010 h t h4 h10 h0 _x19
  have h13 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h15 : ¬ p true 4 5 := fun t => c623 h _x27 _x23 h13 _x37 t h1
  have h16 : ¬ p true 1 6 := fun t => c207 h _x27 _x23 h13 _x37 h5 t
  have h17 : ¬ p true 2 5 := fun t => c683 h _x27 h14 _x37 _x34 t h1
  exact c1356 h h2 h7 h6 h16 h9 h17 h8 h15
theorem c19957 (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x42 : p true 5 6) (_x4 : p false 0 4) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h2 : ¬ p false 2 6 := fun t => c460 h _x4 _x2 t _x11 h0 _x19
  have h3 : ¬ p false 0 6 := fun t => c18950 h t _x4 _x11 _x14 _x19
  have h4 : p true 2 6 := Classical.byContradiction (fun t => c15 h h2 t)
  have h5 : ¬ p true 0 5 := fun t => c685 h t h1 _x37 _x34 h4 _x42
  have h6 : ¬ p true 1 3 := fun t => c18613 h _x3 _x30 h4 t _x34
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h6)
  have h9 : ¬ p false 3 4 := fun t => c19000 h t h7 _x4 _x14 h8
  exact c17025 h _x2 _x11 h9 h3 _x19 _x14 h0 h2 _x4 h8
theorem c19958 (_x19 : p false 4 5) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 5 := Classical.byContradiction (fun t => c19955 h t _x25 _x27 _x34 _x39 _x37)
  have h2 : p true 5 6 := Classical.byContradiction (fun t => c19954 h t _x25 _x27 _x34 _x39 _x37)
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h4 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p true 0 2 := fun t => c19956 h t _x19 _x25 _x27 _x34 _x39 _x37
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h8 : ¬ p false 0 3 := fun t => c17407 h _x25 t h7
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 1 6 := fun t => c19957 h t h8 h7 _x19 h1 h2 h4 _x34 h5 _x37
  have h11 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c239 h _x27 h9 t _x34 h5 h11
  have h13 : ¬ p true 0 5 := fun t => c565 h t h9 _x37 h5 h11 h2
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h16 : ¬ p false 3 5 := fun t => c18899 h h14 h4 h3 t _x19
  have h17 : ¬ p false 3 4 := fun t => c18927 h h0 t h14 h15 h4
  have h18 : ¬ p false 1 3 := fun t => c36 h h4 h3 t h14 h1 _x19
  have h19 : p true 1 3 := Classical.byContradiction (fun t => c8 h h18 t)
  have h20 : p false 0 6 := Classical.byContradiction (fun t => c16773 h h2 h6 h9 h17 t h5 h19 _x27)
  have h21 : p false 1 4 := Classical.byContradiction (fun t => c13310 h h2 _x39 t h16 h19)
  exact c19055 h h0 h21 h14 h1 h20 h4 _x19 h3
theorem c19959 (_x6 : p false 0 6) (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x8 : p false 1 3) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x4 : p false 0 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c136 h _x5 _x4 t _x12 _x8 h0
  have h2 : ¬ p false 2 6 := fun t => c18911 h _x6 t _x8 _x5 _x17
  have h3 : ¬ p false 3 6 := fun t => c18918 h h0 _x6 _x5 t _x12
  exact c2077 h _x2 h2 _x11 _x9 h1 _x12 h3 _x6 h0 _x16 _x8 _x4
theorem c19960 (_x15 : ¬ p false 2 6) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x5 : p false 0 5) (_x16 : ¬ p false 3 4) (_x12 : p false 2 3) (_x19 : ¬ p false 4 5) (_x1 : p false 0 1) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c1815 h _x9 _x13 _x16 _x19 _x6 _x11 _x15 t)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1816 h _x9 _x13 _x16 _x19 _x6 _x11 _x15 t)
  exact c18897 h h1 h0 _x1 _x12 _x5
theorem c19961 (_x32 : p true 1 6) (_x12 : p false 2 3) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x42 : p true 5 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x27 : p true 0 6) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 4 := fun t => c58 h _x4 _x1 h0 _x14 _x12 t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p true 1 3 := fun t => c551 h _x27 _x24 t _x30 h2 _x42
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h3)
  have h5 : ¬ p true 0 5 := fun t => c565 h t _x24 _x37 _x30 _x32 _x42
  have h6 : ¬ p true 3 5 := fun t => c575 h _x27 _x24 t h2 _x30 _x32
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : ¬ p false 1 4 := fun t => c132 h h7 _x4 t h4 _x12 _x14
  have h10 : ¬ p false 2 4 := fun t => c136 h h7 _x4 t _x12 h4 h0
  have h11 : ¬ p false 1 6 := fun t => c19529 h t _x19 _x12 h10 h7 h1 h8 h4 _x14 _x2
  have h12 : ¬ p false 0 6 := fun t => c19959 h t h11 h9 h8 h7 h1 h4 _x12 _x2 _x4
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c19960 h t h12 h11 h10 h9 h7 h1 _x12 _x19 _x1)
  have h14 : ¬ p false 3 6 := fun t => c282 h h7 _x1 h4 t h13 _x14
  have h15 : ¬ p false 5 6 := fun t => c276 h h7 _x1 h4 _x12 h13 t
  exact c1814 h h9 h10 h1 _x19 h12 h11 h14 h15
theorem c19962 (_x2 : p false 0 2) (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : ¬ p false 4 5 := fun t => c19958 h t _x25 _x27 _x34 _x39 _x37
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h h2 t)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c19955 h t _x25 _x27 _x34 _x39 _x37)
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c19954 h t _x25 _x27 _x34 _x39 _x37)
  have h6 : ¬ p true 0 1 := fun t => c19933 h t _x25 _x27 _x34 _x39 _x37
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h8 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : ¬ p false 0 3 := fun t => c17407 h _x25 t _x2
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 0 2 := fun t => c641 h h11 t _x34 h3 h5 _x39
  have h13 : ¬ p true 2 5 := fun t => c683 h _x27 h11 _x37 _x34 t h5
  have h14 : ¬ p true 2 3 := fun t => c671 h _x27 h11 t _x34 h3 h5
  have h15 : ¬ p true 1 3 := fun t => c551 h _x27 h11 t h9 h3 h5
  have h16 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h17 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h15)
  have h18 : ¬ p false 3 4 := fun t => c58 h h8 h7 h1 h4 h16 t
  have h19 : ¬ p true 1 6 := fun t => c19961 h t h16 h11 _x2 h2 h4 h5 h7 h8 _x27 h9 _x37
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : p true 2 6 := Classical.byContradiction (fun t => c1199 h h6 h15 h0 h19 h12 h14 h13 t)
  have h22 : ¬ p true 0 5 := fun t => c685 h t h11 _x37 _x34 h21 h5
  have h23 : ¬ p true 3 5 := fun t => c695 h _x27 h11 t h3 _x34 h21
  have h24 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h22)
  have h25 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h23)
  have h26 : ¬ p false 2 4 := fun t => c136 h h24 h8 t h16 h17 h1
  have h27 : ¬ p false 5 6 := fun t => c324 h h24 _x2 h16 h17 h20 t
  exact c18305 h h20 h24 _x2 h26 h27 h17 h4 h25 h18 h2
theorem c19963 (_x11 : p false 1 6) (_x6 : ¬ p false 0 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x1 : p false 0 1) : False := by
  have h0 : ¬ p false 2 6 := fun t => c352 h _x5 _x3 _x8 _x11 t _x14
  have h1 : ¬ p false 5 6 := fun t => c306 h _x3 _x1 _x11 t _x14 _x12
  have h2 : ¬ p false 3 6 := fun t => c18888 h t _x3 _x14 _x5 _x11
  exact c1813 h _x9 _x13 _x16 _x19 _x6 h0 h2 h1
theorem c19964 (_x25 : ¬ p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : p false 0 4 := Classical.byContradiction (fun t => c4 h t _x25)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c16879 h _x25 t)
  have h3 : p true 5 6 := Classical.byContradiction (fun t => c19954 h t _x25 _x27 _x34 _x39 _x37)
  have h4 : p false 2 5 := Classical.byContradiction (fun t => c19955 h t _x25 _x27 _x34 _x39 _x37)
  have h5 : ¬ p false 4 5 := fun t => c19958 h t _x25 _x27 _x34 _x39 _x37
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h h5 t)
  have h7 : ¬ p false 0 2 := fun t => c19962 h t _x25 _x27 _x34 _x39 _x37
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h7 t)
  have h9 : ¬ p true 1 3 := fun t => c211 h _x27 h8 _x34 h0 t _x39
  have h10 : ¬ p true 3 5 := fun t => c635 h _x27 h8 _x34 _x37 t h3
  have h11 : ¬ p true 0 5 := fun t => c637 h t h8 _x34 _x37 _x39 h3
  have h12 : ¬ p true 2 3 := fun t => c623 h _x27 h8 t _x37 h6 h3
  have h13 : ¬ p true 0 3 := fun t => c641 h t h8 _x34 h6 h3 _x39
  have h14 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h9)
  have h15 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h17 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h19 : ¬ p false 3 4 := fun t => c19000 h t h16 h1 h4 h14
  have h20 : ¬ p false 2 4 := fun t => c42 h h1 h2 h14 h15 h4 t
  have h21 : ¬ p false 1 4 := fun t => c18926 h h17 h1 t h16 h15
  have h22 : ¬ p false 0 6 := fun t => c19614 h t h19 h20 h4 h5 h15 h14 h18 h2
  have h23 : ¬ p false 1 6 := fun t => c19963 h t h22 h21 h20 h19 h18 h17 h16 h14 h5 h4 h2
  have h24 : p false 3 6 := Classical.byContradiction (fun t => c19029 h h21 h16 h5 h18 t h19 h20 h23 h22 h14)
  have h25 : p false 2 6 := Classical.byContradiction (fun t => c19960 h t h22 h23 h20 h21 h16 h19 h17 h5 h2)
  exact c17446 h h17 h24 h1 h16 h8 h14 h25
theorem c19965 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c136 h _x5 _x4 t _x12 _x8 h0
  have h2 : ¬ p false 1 4 := fun t => c132 h _x5 _x4 t _x8 _x12 _x14
  have h3 : ¬ p false 3 4 := fun t => c19000 h t _x5 _x4 _x14 _x8
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h5 : ¬ p false 0 2 := fun t => c18026 h _x4 _x3 t _x8
  have h6 : ¬ p false 0 6 := fun t => c19614 h t h3 h1 _x14 _x19 _x17 _x8 _x3 h4
  have h7 : p false 3 6 := Classical.byContradiction (fun t => c19029 h h2 _x5 _x19 _x3 t h3 h1 _x11 h6 _x8)
  have h8 : p true 0 2 := Classical.byContradiction (fun t => c2 h h5 t)
  have h9 : p false 2 6 := Classical.byContradiction (fun t => c19960 h t h6 _x11 h1 h2 _x5 h3 _x12 _x19 h4)
  exact c17446 h _x12 h7 _x4 _x5 h8 _x8 h9
theorem c19966 (_x17 : p false 3 5) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c136 h _x5 _x4 t _x12 _x8 h0
  have h2 : ¬ p false 1 4 := fun t => c132 h _x5 _x4 t _x8 _x12 _x14
  have h3 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h4 : ¬ p false 3 4 := fun t => c19000 h t _x5 _x4 _x14 _x8
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p false 0 3 := fun t => c19965 h t _x17 _x12 _x11 _x5 _x8 _x4 _x19 _x14
  have h8 : p true 0 3 := Classical.byContradiction (fun t => c3 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c213 h h8 t _x34 h6 h3 _x39
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h11 : ¬ p true 5 6 := fun t => c19961 h h3 _x12 h8 h10 _x19 _x14 t h5 _x4 _x27 h6 _x37
  have h12 : ¬ p false 0 6 := fun t => c19959 h t _x11 h2 _x17 _x5 h4 _x8 _x12 h10 _x4
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c19960 h t h12 _x11 h1 h2 _x5 h4 _x12 _x19 h5)
  exact c276 h _x5 h5 _x8 _x12 h14 h13
theorem c19967 (_x38 : p true 3 5) (_x32 : p true 1 6) (_x1 : p false 0 1) (_x4 : p false 0 4) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 _x40 _x38 _x39
  have h1 : ¬ p true 0 3 := fun t => c575 h _x27 t _x38 _x40 _x30 _x32
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h0)
  have h3 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  exact c4881 h _x4 h3 _x1 h2
theorem c19968 (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h5 : ¬ p true 3 5 := fun t => c19967 h t h4 h0 _x4 h1 _x27 _x34 h3 _x39
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p false 2 3 := fun t => c19966 h h6 t _x11 _x5 _x8 _x4 _x19 _x14 _x27 _x34 _x39 _x37
  have h8 : p true 2 3 := Classical.byContradiction (fun t => c12 h h7 t)
  have h9 : ¬ p true 0 2 := fun t => c209 h h2 t h8 _x39 h4 h3
  have h10 : ¬ p true 0 3 := fun t => c239 h _x27 t h8 _x34 h3 h4
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h9)
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  exact c4881 h _x4 h12 h0 h11
theorem c19969 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x26 : ¬ p true 0 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h2 : ¬ p false 2 4 := fun t => c42 h _x4 h1 _x8 _x17 _x14 t
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c19968 h t h3 _x8 _x4 _x19 _x14 _x27 _x34 _x39 _x37)
  have h5 : ¬ p false 3 4 := fun t => c19000 h t h3 _x4 _x14 _x8
  have h6 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : ¬ p false 0 2 := fun t => c18026 h _x4 _x3 t _x8
  have h10 : ¬ p false 1 4 := fun t => c19006 h _x3 _x4 t _x14 _x17
  have h11 : ¬ p false 0 6 := fun t => c19614 h t h5 h2 _x14 _x19 _x17 _x8 _x3 h1
  have h12 : ¬ p false 2 6 := fun t => c352 h h3 _x3 _x8 h4 t _x14
  have h13 : p true 0 2 := Classical.byContradiction (fun t => c2 h h9 t)
  have h14 : ¬ p false 2 3 := fun t => c19963 h h4 h11 h10 h2 h5 _x3 t h3 _x8 _x19 _x14 h1
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h16 : ¬ p true 1 3 := fun t => c211 h _x27 h13 _x34 h8 t _x39
  have h17 : ¬ p true 1 2 := fun t => c195 h _x27 h13 t h8 _x37 _x39
  have h18 : ¬ p true 3 5 := fun t => c16809 h _x3 _x39 h13 _x8 t _x27 h0 _x14 _x4
  have h19 : ¬ p true 2 5 := fun t => c651 h _x27 h13 t h6 _x37 _x39
  have h20 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h21 : ¬ p true 0 1 := fun t => c173 h h13 t h8 _x37 _x39 h15
  have h22 : ¬ p true 1 6 := fun t => c209 h h7 h13 h20 _x39 t h8
  have h23 : ¬ p true 5 6 := fun t => c623 h _x27 h13 h20 _x37 h6 t
  exact c1355 h h21 h17 h16 h22 _x26 h19 h18 h23
theorem c19970 (_x23 : p true 0 2) (_x24 : p true 0 3) (_x26 : ¬ p true 0 5) (_x1 : p false 0 1) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p true 1 3 := fun t => c211 h _x27 _x23 _x34 h0 t _x39
  have h2 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h0 _x37 _x39
  have h3 : ¬ p true 3 5 := fun t => c639 h _x27 _x23 _x34 _x40 t _x39
  have h4 : ¬ p true 2 5 := fun t => c651 h _x27 _x23 t _x40 _x37 _x39
  have h5 : ¬ p true 1 6 := fun t => c213 h _x24 _x23 _x34 h0 t _x39
  have h6 : ¬ p true 5 6 := fun t => c641 h _x24 _x23 _x34 _x40 t _x39
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1355 h t h2 h1 h5 _x26 h4 h3 h6)
  have h8 : ¬ p true 2 3 := fun t => c167 h _x27 h7 h0 _x34 t _x39
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c19930 h t h6 _x26 h3 h2 h8 h7 _x1 _x34 _x39 _x37)
  exact c169 h _x24 h7 h0 _x34 h9 _x39
theorem c19971 (_x17 : p false 3 5) (_x26 : ¬ p true 0 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c19968 h t h0 _x8 _x4 _x19 _x14 _x27 _x34 _x39 _x37)
  have h2 : ¬ p false 3 4 := fun t => c19000 h t h0 _x4 _x14 _x8
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h4 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p false 2 4 := fun t => c42 h _x4 h3 _x8 _x17 _x14 t
  have h8 : ¬ p false 0 3 := fun t => c19969 h t _x17 _x26 _x8 _x4 _x19 _x14 _x27 _x34 _x39 _x37
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 0 2 := fun t => c19970 h t h9 _x26 h3 h4 _x27 _x34 _x39 _x37
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h12 : ¬ p false 2 3 := fun t => c19529 h h1 _x19 t h7 h0 h2 _x17 _x8 _x14 h11
  have h13 : ¬ p false 2 6 := fun t => c338 h h0 h11 t h1 _x8 _x17
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h12 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h16 : ¬ p true 0 1 := fun t => c167 h _x27 t h6 _x34 h14 _x39
  have h17 : ¬ p true 1 2 := fun t => c251 h _x27 h5 h6 t h14 _x39
  have h18 : ¬ p true 1 6 := fun t => c239 h _x27 h9 h14 _x34 h6 t
  have h19 : ¬ p true 1 3 := fun t => c18613 h h8 h6 h15 t _x34
  exact c18313 h h14 h18 h9 h19 h16 _x27 h17 h3 _x8 _x14 _x17 _x37 h15 h4
theorem c19972 (_x26 : ¬ p true 0 5) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c19968 h t h2 _x8 _x4 _x19 _x14 _x27 _x34 _x39 _x37)
  have h4 : ¬ p false 4 6 := fun t => c18941 h t h2 _x14 h3 _x4
  have h5 : p true 4 6 := Classical.byContradiction (fun t => c20 h h4 t)
  have h6 : ¬ p false 3 5 := fun t => c19971 h t _x26 _x8 _x4 _x19 _x14 _x27 _x34 _x39 _x37
  have h7 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h8 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 h1 h7 _x39
  have h9 : ¬ p true 5 6 := fun t => c2332 h _x37 h7 t h5 h1 _x39
  have h10 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : ¬ p false 0 3 := fun t => c4881 h _x4 t h0 h10
  have h13 : ¬ p false 3 6 := fun t => c18418 h t _x4 _x8 _x39 h2 h10 h7 _x37 h1
  have h14 : ¬ p false 2 4 := fun t => c426 h _x4 h0 h3 h11 _x14 t
  have h15 : ¬ p false 2 3 := fun t => c324 h h2 h10 t _x8 h3 h11
  have h16 : ¬ p false 1 4 := fun t => c456 h _x4 h10 _x14 h11 h3 t
  exact c1617 h h12 h15 h6 h13 h16 h14 _x19 h4
theorem c19973 (_x22 : p true 0 1) (_x24 : p true 0 3) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c19972 h t _x8 _x4 _x19 _x14 _x27 _x34 _x39 _x37)
  have h2 : ¬ p true 2 6 := fun t => c699 h h1 _x24 _x39 t _x34 h0
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p true 3 5 := fun t => c519 h _x27 _x22 h5 h0 t _x39
  have h7 : ¬ p true 5 6 := fun t => c521 h _x24 _x22 h5 h0 t _x39
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h9 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h7)
  have h10 : ¬ p false 2 4 := fun t => c42 h _x4 h4 _x8 h8 _x14 t
  exact c19934 h h1 h10 _x19 h3 h8 h9 h4 _x27 _x34 _x39 _x37
theorem c19974 (_x24 : p true 0 3) (_x8 : p false 1 3) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c19972 h t _x8 _x4 _x19 _x14 _x27 _x34 _x39 _x37)
  have h4 : ¬ p true 2 3 := fun t => c739 h _x27 h3 h2 _x34 t _x39
  have h5 : ¬ p true 2 5 := fun t => c733 h _x27 h3 t _x34 _x37 _x39
  have h6 : ¬ p true 1 3 := fun t => c10284 h h3 t
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h8 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h9 : ¬ p true 1 6 := fun t => c579 h h3 _x24 _x39 t h8 h2
  have h10 : ¬ p true 2 6 := fun t => c699 h h3 _x24 _x39 t _x34 h2
  have h11 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h9)
  have h12 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  have h13 : ¬ p false 4 6 := fun t => c408 h _x4 h7 h0 _x14 h12 t
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h15 : ¬ p true 0 1 := fun t => c19973 h t _x24 _x8 _x4 _x19 _x14 _x27 _x34 _x39 _x37
  have h16 : p true 0 2 := Classical.byContradiction (fun t => c1199 h h15 h6 h1 h9 t h4 h5 h10)
  have h17 : ¬ p true 5 6 := fun t => c637 h h3 h16 _x34 _x37 _x39 t
  have h18 : ¬ p true 3 5 := fun t => c643 h h3 h16 _x34 h14 _x39 t
  have h19 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h17)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h21 : ¬ p false 2 4 := fun t => c426 h _x4 h7 h11 h19 _x14 t
  exact c19934 h h3 h21 _x19 h12 h20 h19 h7 _x27 _x34 _x39 _x37
theorem c19975 (_x8 : p false 1 3) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p false 0 1 := Classical.byContradiction (fun t => c17144 h _x4 _x8 t)
  have h3 : p true 0 5 := Classical.byContradiction (fun t => c19972 h t _x8 _x4 _x19 _x14 _x27 _x34 _x39 _x37)
  have h4 : ¬ p true 0 3 := fun t => c19974 h t _x8 _x4 _x19 _x14 _x27 _x34 _x39 _x37
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p false 0 2 := fun t => c18026 h _x4 h5 t _x8
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 5 6 := fun t => c637 h h3 h7 _x34 _x37 _x39 t
  have h9 : ¬ p true 3 5 := fun t => c16809 h h5 _x39 h7 _x8 t _x27 h0 _x14 _x4
  have h10 : ¬ p true 2 6 := fun t => c659 h h3 h7 t _x39 _x37 h1
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h8)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h9)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h10)
  exact c18985 h h11 h5 h2 h13 h12
theorem c19976 (_x1 : p false 0 1) (_x29 : p true 1 3) (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 _x30 _x29 _x39
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h6 : ¬ p false 0 3 := fun t => c4881 h _x4 t _x1 h2
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : ¬ p true 2 6 := fun t => c18613 h h6 _x30 t _x29 _x34
  have h9 : ¬ p true 5 6 := fun t => c551 h _x27 h7 _x29 _x30 h5 t
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h9)
  have h12 : ¬ p false 4 6 := fun t => c408 h _x4 _x1 h0 _x14 h10 t
  have h13 : ¬ p false 1 4 := fun t => c18913 h h11 h10 h4 _x4 t
  have h14 : ¬ p false 2 4 := fun t => c414 h _x4 _x1 h0 h11 h10 t
  have h15 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h16 : ¬ p false 1 6 := fun t => c19950 h h13 _x19 _x1 h14 _x14 h10 t h12 h6 h2 h4 h11
  have h17 : p true 1 6 := Classical.byContradiction (fun t => c11 h h16 t)
  have h18 : ¬ p true 3 5 := fun t => c19967 h t h17 _x1 _x4 h5 _x27 _x34 _x30 _x39
  have h19 : ¬ p true 2 3 := fun t => c239 h _x27 h7 t _x34 _x30 h17
  exact c19935 h h19 h15 h3 h8 h18 h9 _x1 _x27 _x34 _x30 _x39
theorem c19977 (_x4 : p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p false 1 3 := fun t => c19975 h t _x4 _x19 _x14 _x27 _x34 _x39 _x37
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : ¬ p true 1 2 := fun t => c255 h _x27 h2 _x34 t h5 _x39
  have h8 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 h3 h5 _x39
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c19976 h t h5 _x4 _x19 _x14 _x27 _x34 h3 _x39
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 2 3 := fun t => c167 h _x27 h11 h3 _x34 t _x39
  have h13 : ¬ p true 3 5 := fun t => c519 h _x27 h11 h3 h1 t _x39
  have h14 : ¬ p true 5 6 := fun t => c503 h _x27 h11 h5 _x37 h1 t
  have h15 : ¬ p true 2 6 := fun t => c19507 h h5 h9 h11 _x34 t _x39 _x37
  exact c1555 h h8 h7 h12 h15 h6 h0 h13 h14
theorem c19978 (_x22 : p true 0 1) (_x29 : p true 1 3) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 h1 _x29 _x39
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h5 : ¬ p true 1 2 := fun t => c255 h _x27 h4 _x34 t _x29 _x39
  have h6 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h7 : ¬ p true 2 3 := fun t => c167 h _x27 _x22 h1 _x34 t _x39
  have h8 : ¬ p true 3 5 := fun t => c519 h _x27 _x22 h1 _x40 t _x39
  have h9 : ¬ p true 5 6 := fun t => c503 h _x27 _x22 _x29 _x37 _x40 t
  have h10 : ¬ p true 2 6 := fun t => c19507 h _x29 h3 _x22 _x34 t _x39 _x37
  exact c1555 h h2 h5 h7 h10 h6 h0 h8 h9
theorem c19979 (_x13 : ¬ p false 2 4) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x15 : p false 2 6) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 0 5 := fun t => c10284 h t h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p false 2 3 := fun t => c298 h h3 _x1 _x11 _x15 t _x17
  have h5 : ¬ p false 3 6 := fun t => c18908 h t _x15 _x17 h3 _x1
  have h6 : p false 4 6 := Classical.byContradiction (fun t => c19843 h _x17 _x8 _x11 _x3 _x13 _x19 _x4 t h3 _x1 _x2 _x15)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c8534 h t _x19 _x8 h5 _x13 _x14 h4 _x15 _x1 _x3 h0)
  exact c462 h h3 _x2 _x15 h6 h7 h0
theorem c19980 (_x36 : ¬ p true 2 6) (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x8 : ¬ p false 1 3) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h2 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : ¬ p true 0 1 := fun t => c19978 h t h4 h3 _x27 _x34 _x39 _x37
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 h7 h4 _x39
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h8)
  have h10 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h10)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h13 : ¬ p true 1 2 := fun t => c255 h _x27 h12 _x34 t h4 _x39
  have h14 : ¬ p false 0 4 := fun t => c19977 h t _x19 _x14 _x27 _x34 _x39 _x37
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h16 : ¬ p true 2 5 := fun t => c19831 h t h13 _x27 _x42 h12 h8 _x34 h3 _x36 _x39 _x37
  have h17 : p true 2 3 := Classical.byContradiction (fun t => c1555 h h8 h13 t _x36 h10 h0 _x38 _x42)
  have h18 : ¬ p false 0 3 := fun t => c18985 h h1 t h6 h15 h2
  have h19 : ¬ p true 1 6 := fun t => c257 h _x27 h12 _x34 h17 h4 t
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h19)
  have h21 : ¬ p false 2 3 := fun t => c298 h h11 h6 h20 h15 t h2
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c19979 h t h20 h18 h15 h2 h6 h9 _x8 h14 _x19 _x14)
  have h23 : ¬ p false 4 6 := fun t => c18906 h t h1 h11 h22 h6
  have h24 : ¬ p false 1 4 := fun t => c396 h h11 h6 t h22 h15 h1
  exact c13096 h h16 h19 h14 _x19 h18 h23 h21 h24 _x8
theorem c19981 (_x42 : ¬ p true 5 6) (_x38 : ¬ p true 3 5) (_x8 : ¬ p false 1 3) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h4 : ¬ p true 0 1 := fun t => c19978 h t h3 h2 _x27 _x34 _x39 _x37
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 h6 h3 _x39
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h9 : ¬ p false 0 4 := fun t => c19977 h t _x19 _x14 _x27 _x34 _x39 _x37
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t _x42)
  have h12 : p true 2 6 := Classical.byContradiction (fun t => c19980 h t _x42 _x38 _x8 _x19 _x14 _x27 _x34 _x39 _x37)
  have h13 : p false 0 3 := Classical.byContradiction (fun t => c18613 h t h6 h12 h3 _x34)
  have h14 : ¬ p true 2 3 := fun t => c253 h _x27 h10 h6 h3 t h12
  have h15 : ¬ p false 1 6 := fun t => c18983 h h13 h1 t h11 h8
  have h16 : ¬ p false 3 6 := fun t => c18982 h h0 h13 t h11 h8
  have h17 : ¬ p false 2 6 := fun t => c18985 h h11 h13 h5 t h1
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h14)
  have h19 : ¬ p false 1 4 := fun t => c19636 h h15 _x14 h1 _x27 h9 h3 h13 h5 _x34 t _x37
  have h20 : ¬ p false 0 6 := fun t => c18975 h t h11 h18 h1 h5
  have h21 : p false 3 4 := Classical.byContradiction (fun t => c1826 h h9 h19 t _x19 h20 h15 h17 h16)
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c17325 h h13 h0 t h11 h1 h8 _x19 _x14 h17 h20 h9)
  exact c64 h h8 h5 h0 h1 h21 h22
theorem c19982 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 1 6 := fun t => c18983 h _x3 _x17 t _x21 _x2
  have h4 : ¬ p false 3 6 := fun t => c18982 h h0 _x3 t _x21 _x2
  have h5 : ¬ p false 2 6 := fun t => c18985 h _x21 _x3 _x1 t _x17
  have h6 : ¬ p false 0 6 := fun t => c18975 h t _x21 _x12 _x17 _x1
  have h7 : ¬ p false 1 4 := fun t => c19636 h h3 _x14 _x17 _x27 _x4 _x29 _x3 _x1 _x34 t _x37
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c17325 h _x3 h0 t _x21 _x17 _x2 _x19 _x14 h5 h6 _x4)
  have h9 : p false 3 4 := Classical.byContradiction (fun t => c1826 h _x4 h7 t _x19 h6 h3 h5 h4)
  exact c18931 h h9 _x1 _x17 h8 h2
theorem c19983 (_x11 : ¬ p false 1 6) (_x16 : ¬ p false 3 4) (_x9 : ¬ p false 1 4) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c1822 h _x4 _x9 _x16 _x19 _x11 _x15 t _x21)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c1825 h _x4 _x9 _x16 _x19 t _x11 _x15 _x21)
  exact c19015 h h1 h0 _x14 _x17 _x1
theorem c19984 (_x13 : p false 2 4) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 4 := fun t => c92 h _x3 _x2 _x13 t h0 _x17
  have h2 : ¬ p false 3 4 := fun t => c18931 h t _x1 _x17 _x13 _x5
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c19983 h t h2 h1 _x15 _x21 _x17 _x1 _x4 _x19 _x14)
  have h4 : ¬ p false 0 6 := fun t => c358 h t _x3 _x12 _x14 h0 h3
  have h5 : ¬ p false 3 6 := fun t => c18888 h t _x3 _x14 _x5 h3
  exact c1823 h _x4 h1 h2 _x19 h4 _x15 h5 _x21
theorem c19985 (_x11 : p false 1 6) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 4 := fun t => c19638 h _x2 _x15 _x11 _x13 _x14 _x17 _x4 _x5 _x3 t
  have h2 : ¬ p false 0 6 := fun t => c358 h t _x3 _x12 _x14 h0 _x11
  exact c17295 h h1 _x5 _x13 _x3 _x21 _x19 _x14 _x15 h2 _x4
theorem c19986 (_x15 : ¬ p false 2 6) (_x12 : p false 2 3) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 5 6 := fun t => c19982 h t _x12 _x3 _x17 _x1 _x2 _x29 _x4 _x19 _x14 _x27 _x34 _x37
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : ¬ p false 2 4 := fun t => c19984 h t _x15 h0 _x12 _x3 _x17 _x1 _x2 h2 _x4 _x19 _x14
  have h4 : ¬ p false 1 6 := fun t => c19985 h t h3 _x15 h0 _x12 _x3 _x17 _x2 h2 _x4 _x19 _x14
  have h5 : ¬ p false 1 4 := fun t => c19636 h h4 _x14 _x17 _x27 _x4 _x29 _x3 _x1 _x34 t _x37
  have h6 : p false 3 6 := Classical.byContradiction (fun t => c1827 h _x4 h5 h3 _x19 h4 _x15 t h0)
  have h7 : p false 0 6 := Classical.byContradiction (fun t => c1830 h _x4 h5 h3 _x19 t h4 _x15 h0)
  exact c19015 h h7 h6 _x14 _x17 _x1
theorem c19987 (_x12 : p false 2 3) (_x3 : p false 0 3) (_x37 : p true 3 4) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c19982 h t _x12 _x3 _x17 _x1 _x2 _x29 _x4 _x19 _x14 _x27 _x34 _x37
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c19986 h t _x12 _x3 _x17 _x1 _x2 _x29 _x4 _x19 _x14 _x27 _x34 _x37)
  have h3 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t h2 _x14 _x17
  have h4 : ¬ p false 3 6 := fun t => c288 h _x3 _x1 h0 _x14 h2 t
  have h5 : ¬ p false 0 6 := fun t => c19016 h h0 t _x17 _x3 h2
  have h6 : ¬ p false 1 4 := fun t => c19636 h h3 _x14 _x17 _x27 _x4 _x29 _x3 _x1 _x34 t _x37
  have h7 : p false 3 4 := Classical.byContradiction (fun t => c1824 h _x4 h6 t _x19 h5 h3 h4 h1)
  have h8 : p false 2 4 := Classical.byContradiction (fun t => c1829 h _x4 h6 t _x19 h5 h3 h4 h1)
  exact c64 h _x2 _x1 h0 _x17 h7 h8
theorem c19988 (_x38 : ¬ p true 3 5) (_x8 : ¬ p false 1 3) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h2 : ¬ p true 0 1 := fun t => c19978 h t h1 h0 _x27 _x34 _x39 _x37
  have h3 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 h4 h1 _x39
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h5)
  have h7 : ¬ p false 0 4 := fun t => c19977 h t _x19 _x14 _x27 _x34 _x39 _x37
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h9 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c19981 h t _x38 _x8 _x19 _x14 _x27 _x34 _x39 _x37)
  have h11 : ¬ p true 0 3 := fun t => c551 h _x27 t h1 h4 h0 h10
  have h12 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h11)
  have h13 : ¬ p false 2 3 := fun t => c19987 h t h12 _x37 h9 h3 h6 h1 h7 _x19 _x14 _x27 _x34
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h13 t)
  have h15 : ¬ p true 1 6 := fun t => c257 h _x27 h8 _x34 h14 h1 t
  have h16 : ¬ p true 2 6 := fun t => c253 h _x27 h8 h4 h1 h14 t
  have h17 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h15)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  exact c300 h h12 h3 h17 h18 _x14 h9
theorem c19989 (_x3 : p false 0 3) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x29 : p true 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h1)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p true 2 6 := fun t => c18429 h _x3 _x21 _x11 _x27 h2 _x2 _x38 t h3
  have h5 : ¬ p false 3 5 := fun t => c18983 h _x3 t _x11 _x21 _x2
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h4)
  have h7 : ¬ p false 4 6 := fun t => c19097 h h0 _x29 t h5 _x14 h2
  have h8 : p false 0 6 := Classical.byContradiction (fun t => c6727 h h5 t _x29)
  have h9 : ¬ p false 2 4 := fun t => c13367 h _x3 _x11 _x1 _x2 h2 _x14 _x21 h0 h6 t
  exact c18925 h h0 _x3 h6 h8 _x19 _x1 _x4 _x11 h2 h7 _x14 h9
theorem c19990 (_x17 : ¬ p false 3 5) (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x21 : p false 5 6) (_x32 : ¬ p true 1 6) (_x35 : ¬ p true 2 5) (_x1 : p false 0 1) (_x2 : p false 0 2) (_x8 : ¬ p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c11 h t _x32)
  have h2 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t h2
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 4 6 := fun t => c19097 h h0 h2 t _x17 _x14 h4
  have h6 : p false 0 6 := Classical.byContradiction (fun t => c6727 h _x17 t h2)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c19844 h _x8 h1 _x14 _x3 t _x19 _x4 h5 h2 _x1 _x2 _x15)
  have h8 : ¬ p false 1 4 := fun t => c492 h h6 h4 h0 t h7 _x15
  have h9 : ¬ p false 2 3 := fun t => c19120 h _x21 h4 h1 h7 t _x1 _x15
  exact c13096 h _x35 _x32 _x4 _x19 _x3 h5 h9 h8 _x8
theorem c19991 (_x8 : ¬ p false 1 3) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 4 := fun t => c19977 h t _x19 _x14 _x27 _x34 _x39 _x37
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : p true 1 3 := Classical.byContradiction (fun t => c8 h _x8 t)
  have h5 : ¬ p true 0 5 := fun t => c10284 h t h4
  have h6 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 h3 h4 _x39
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h8 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h6)
  have h9 : ¬ p true 0 1 := fun t => c19978 h t h4 h1 _x27 _x34 _x39 _x37
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h9)
  have h11 : p true 3 5 := Classical.byContradiction (fun t => c19988 h t _x8 _x19 _x14 _x27 _x34 _x39 _x37)
  have h12 : ¬ p true 2 5 := fun t => c711 h _x27 h2 _x34 t h11 _x39
  have h13 : ¬ p true 1 6 := fun t => c605 h _x27 h2 h1 h11 h4 t
  have h14 : ¬ p true 5 6 := fun t => c587 h _x27 h2 h3 h4 h11 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h17 : ¬ p false 0 3 := fun t => c19989 h t h16 h15 h11 h10 h8 h4 h0 _x19 _x14 _x27
  have h18 : ¬ p true 2 6 := fun t => c18613 h h17 h3 t h4 _x34
  have h19 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h18)
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c19990 h t h19 h17 h16 h13 h12 h10 h8 _x8 h0 _x19 _x14)
  have h21 : ¬ p false 2 3 := fun t => c308 h h8 h10 h15 h16 h20 t
  have h22 : p false 2 4 := Classical.byContradiction (fun t => c19979 h t h15 h17 h19 h20 h10 h8 _x8 h0 _x19 _x14)
  have h23 : ¬ p false 4 6 := fun t => c18906 h t h16 h7 h22 h10
  have h24 : ¬ p false 1 4 := fun t => c396 h h7 h10 t h22 h19 h16
  exact c13096 h h12 h13 h0 _x19 h17 h23 h21 h24 _x8
theorem c19992 (_x42 : p true 5 6) (_x36 : ¬ p true 2 6) (_x32 : ¬ p true 1 6) (_x23 : ¬ p true 0 2) (_x22 : ¬ p true 0 1) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 3 := fun t => c707 h _x27 _x25 _x34 t _x38 _x42
  have h2 : ¬ p true 1 3 := fun t => c587 h _x27 _x25 _x30 t _x38 _x42
  exact c1199 h _x22 h2 h0 _x32 _x23 h1 _x35 _x36
theorem c19993 (_x5 : p false 0 5) (_x17 : ¬ p false 3 5) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x11 : p false 1 6) (_x3 : ¬ p false 0 3) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 2 3 := fun t => c324 h _x5 _x2 t _x8 _x11 _x21
  have h1 : ¬ p false 1 4 := fun t => c17999 h _x21 t _x17 _x5 _x18 _x4 _x3 _x11 _x2 _x8 _x19
  have h2 : p false 2 4 := Classical.byContradiction (fun t => c1621 h _x3 h0 _x17 _x18 _x4 h1 t _x19)
  have h3 : p false 4 6 := Classical.byContradiction (fun t => c1619 h _x3 h0 _x17 _x18 _x4 h1 _x19 t)
  exact c18906 h h3 _x21 _x5 h2 _x1
theorem c19994 (_x3 : ¬ p false 0 3) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 h1 _x38 _x39
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h2)
  have h4 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 h1 _x38 _x39
  have h5 : ¬ p true 2 5 := fun t => c711 h _x27 _x25 _x34 t _x38 _x39
  have h6 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h7 : ¬ p true 1 6 := fun t => c575 h _x27 h6 _x38 h1 _x30 t
  have h8 : ¬ p true 2 6 := fun t => c695 h _x27 h6 _x38 h1 _x34 t
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h8)
  have h11 : ¬ p true 5 6 := fun t => c19992 h t h8 h7 h2 h4 h5 _x38 _x25 _x27 _x34 _x30
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h11)
  have h13 : ¬ p false 3 6 := fun t => c284 h h3 _x1 _x8 t h12 _x14
  have h14 : ¬ p false 3 5 := fun t => c280 h h3 _x1 _x8 t h12 h10
  have h15 : ¬ p false 0 5 := fun t => c19993 h t h14 h13 h12 h9 _x3 h3 _x1 _x8 _x4 _x19
  have h16 : p true 0 5 := Classical.byContradiction (fun t => c5 h h15 t)
  have h17 : ¬ p true 1 3 := fun t => c10284 h h16 t
  have h18 : ¬ p true 2 3 := fun t => c739 h _x27 h16 h1 _x34 t _x39
  exact c1199 h h4 h17 h0 h7 h2 h18 h5 h8
theorem c19995 (_x36 : p true 2 6) (_x3 : p false 0 3) (_x38 : p true 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x40 : p true 4 5) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 _x40 _x38 _x39
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h1)
  have h3 : ¬ p true 0 5 := fun t => c713 h t _x25 _x34 _x36 _x39 _x38
  have h4 : ¬ p true 2 3 := fun t => c725 h _x27 _x25 _x40 _x38 t _x36
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h6 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h4)
  exact c18896 h h0 h5 _x3 h2 _x8 _x14 h6 _x1
theorem c19996 (_x38 : p true 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p true 2 5 := fun t => c711 h _x27 _x25 _x34 t _x38 _x39
  have h3 : ¬ p true 0 1 := fun t => c519 h _x27 t _x30 h1 _x38 _x39
  have h4 : ¬ p true 0 2 := fun t => c639 h _x27 t _x34 h1 _x38 _x39
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : p false 0 3 := Classical.byContradiction (fun t => c19994 h t _x38 _x1 _x8 _x4 _x19 _x14 _x25 _x27 _x34 _x30 _x39)
  have h7 : ¬ p true 2 6 := fun t => c19995 h t h6 _x38 _x1 _x8 h1 _x14 _x25 _x27 _x34 _x39
  have h8 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h7)
  have h9 : ¬ p false 5 6 := fun t => c344 h h6 h5 h8 t h0 _x8
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h9 t)
  have h11 : ¬ p true 2 3 := fun t => c707 h _x27 _x25 _x34 t _x38 h10
  have h12 : p true 1 6 := Classical.byContradiction (fun t => c19992 h h10 h7 t h4 h3 h2 _x38 _x25 _x27 _x34 _x30)
  have h13 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h11)
  have h14 : ¬ p true 0 5 := fun t => c593 h t _x25 _x30 h12 _x39 _x38
  have h15 : ¬ p false 0 5 := fun t => c18896 h h0 t h6 h5 _x8 _x14 h13 _x1
  exact c5 h h15 h14
theorem c19997 (_x15 : p false 2 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 4 := fun t => c19609 h _x14 _x17 _x2 _x8 _x3 _x1 t
  have h2 : ¬ p false 0 6 := fun t => c350 h t _x3 _x8 h0 _x14 _x15
  have h3 : ¬ p false 3 6 := fun t => c288 h _x3 _x1 h0 _x14 _x15 t
  have h4 : ¬ p false 5 6 := fun t => c344 h _x3 _x2 _x15 t h0 _x8
  have h5 : ¬ p false 1 6 := fun t => c300 h _x3 _x1 t _x15 _x14 _x17
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c1824 h _x4 h1 t _x19 h2 h5 h3 h4)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c1829 h _x4 h1 t _x19 h2 h5 h3 h4)
  exact c64 h _x2 _x1 h0 _x17 h6 h7
theorem c19998 (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c19997 h t _x3 _x2 _x17 _x1 _x8 _x4 _x19 _x14
  have h2 : ¬ p false 1 4 := fun t => c19609 h _x14 _x17 _x2 _x8 _x3 _x1 t
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c19983 h _x11 t h2 h1 _x21 _x17 _x1 _x4 _x19 _x14)
  have h4 : ¬ p false 2 4 := fun t => c64 h _x2 _x1 h0 _x17 h3 t
  have h5 : ¬ p false 3 6 := fun t => c14306 h _x2 t _x11 _x14 _x1 _x3 h4 _x21 h0 h1 h3 _x8
  exact c1827 h _x4 h2 h4 _x19 _x11 h1 h5 _x21
theorem c19999 (_x21 : ¬ p false 5 6) (_x3 : p false 0 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c19997 h t _x3 _x2 _x17 _x1 _x8 _x4 _x19 _x14
  have h2 : ¬ p false 1 4 := fun t => c19609 h _x14 _x17 _x2 _x8 _x3 _x1 t
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c19998 h t _x21 _x3 _x2 _x17 _x1 _x8 _x4 _x19 _x14)
  have h4 : ¬ p false 3 6 := fun t => c332 h _x3 _x2 _x14 h0 h3 t
  have h5 : ¬ p false 0 6 := fun t => c334 h t _x2 _x14 _x17 _x8 h3
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c1823 h _x4 h2 t _x19 h5 h1 h4 _x21)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c1828 h _x4 h2 t _x19 h5 h1 h4 _x21)
  exact c64 h _x2 _x1 h0 _x17 h6 h7
theorem c20000 (_x3 : p false 0 3) (_x2 : p false 0 2) (_x14 : p false 2 5) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 6 := fun t => c19997 h t _x3 _x2 _x17 _x1 _x8 _x4 _x19 _x14
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c19999 h t _x3 _x2 _x17 _x1 _x8 _x4 _x19 _x14)
  have h3 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 _x8 t h2 _x14
  have h4 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 _x14 h2 t _x8
  have h5 : ¬ p false 0 6 := fun t => c18974 h h2 t _x14 _x8 _x3
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c18308 h h1 h3 _x19 _x3 h5 h4 _x1 _x8 _x14 _x17 t)
  have h7 : p false 2 4 := Classical.byContradiction (fun t => c17325 h _x3 h0 t h2 _x17 _x2 _x19 _x14 h1 h5 _x4)
  exact c64 h _x2 _x1 h0 _x17 h6 h7
theorem c20001 (_x13 : p false 2 4) (_x12 : p false 2 3) (_x11 : ¬ p false 1 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c18976 h _x21 t _x17 _x2 _x8
  have h2 : ¬ p false 1 4 := fun t => c46 h _x5 _x1 t _x13 _x12 _x17
  exact c17321 h _x5 h2 _x11 h0 _x13 _x21 _x2 _x19 _x15 h1 _x4 _x8
theorem c20002 (_x11 : ¬ p false 1 6) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x24 : p true 0 3) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p false 0 6 := fun t => c18976 h _x21 t _x17 _x2 _x8
  have h1 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h2 : ¬ p true 2 3 := fun t => c239 h _x27 _x24 t _x34 _x30 h1
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : ¬ p false 2 4 := fun t => c20001 h t h3 _x11 _x21 _x5 _x15 _x2 _x17 _x1 _x8 _x4 _x19
  have h5 : p false 1 4 := Classical.byContradiction (fun t => c1831 h _x4 t h4 _x19 h0 _x11 _x15 _x18)
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c1821 h _x4 h4 t _x19 h0 _x11 _x15 _x18)
  exact c18932 h _x17 h6 h5 _x2 _x5
theorem c20003 (_x33 : p true 2 3) (_x26 : ¬ p true 0 5) (_x22 : ¬ p true 0 1) (_x36 : p true 2 6) (_x24 : p true 0 3) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 5 6 := fun t => c671 h _x27 _x24 _x33 _x34 _x40 t
  exact c19938 h _x24 _x40 _x33 _x26 _x36 _x38 h0 _x22 _x27 _x34 _x30 _x37
theorem c20004 (_x21 : p false 5 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p false 0 3 := fun t => c20000 h t _x2 _x14 _x17 _x1 _x8 _x4 _x19
  have h1 : p true 0 3 := Classical.byContradiction (fun t => c3 h h0 t)
  have h2 : ¬ p false 3 6 := fun t => c284 h _x2 _x1 _x8 t _x21 _x14
  have h3 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t _x21 _x17 _x12
  exact c20002 h h3 h2 _x21 _x5 _x15 h1 _x2 _x17 _x1 _x8 _x4 _x19 _x27 _x34 _x30
theorem c20005 (_x13 : ¬ p false 2 4) (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c1827 h _x4 t _x13 _x19 _x11 _x15 _x18 _x21)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c1817 h _x4 _x13 t _x19 _x11 _x15 _x18 _x21)
  exact c18932 h _x17 h1 h0 _x2 _x5
theorem c20006 (_x18 : ¬ p false 3 6) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 2 4 := Classical.byContradiction (fun t => c20005 h t _x18 _x11 _x21 _x5 _x15 _x2 _x17 _x4 _x19)
  have h1 : ¬ p false 1 4 := fun t => c46 h _x5 _x1 t h0 _x12 _x17
  have h2 : ¬ p false 3 4 := fun t => c18931 h t _x1 _x17 h0 _x5
  exact c1822 h _x4 h1 h2 _x19 _x11 _x15 _x18 _x21
theorem c20007 (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c46 h _x5 _x1 t _x13 _x12 _x17
  have h1 : ¬ p false 3 4 := fun t => c18931 h t _x1 _x17 _x13 _x5
  exact c19983 h _x11 h1 h0 _x15 _x21 _x17 _x1 _x4 _x19 _x14
theorem c20008 (_x11 : ¬ p false 1 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 3 6 := Classical.byContradiction (fun t => c20006 h t _x11 _x21 _x12 _x5 _x15 _x2 _x17 _x1 _x4 _x19)
  have h1 : ¬ p false 0 6 := fun t => c18915 h h0 t _x14 _x8 _x5
  have h2 : ¬ p false 2 4 := fun t => c20007 h t _x11 _x21 _x12 _x5 _x15 _x17 _x1 _x4 _x19 _x14
  have h3 : p false 3 4 := Classical.byContradiction (fun t => c19611 h _x21 _x15 t _x12 _x5 h1 _x19 h2 _x4 _x2)
  have h4 : p false 1 4 := Classical.byContradiction (fun t => c1830 h _x4 t h2 _x19 h1 _x11 _x15 _x21)
  exact c18932 h _x17 h3 h4 _x2 _x5
theorem c20009 (_x13 : ¬ p false 2 4) (_x6 : ¬ p false 0 6) (_x18 : ¬ p false 3 6) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 4 := Classical.byContradiction (fun t => c1828 h _x4 t _x13 _x19 _x6 _x15 _x18 _x21)
  have h1 : p false 3 4 := Classical.byContradiction (fun t => c19611 h _x21 _x15 t _x12 _x5 _x6 _x19 _x13 _x4 _x2)
  exact c18932 h _x17 h1 h0 _x2 _x5
theorem c20010 (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x5 : p false 0 5) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 6 := Classical.byContradiction (fun t => c20008 h t _x21 _x12 _x5 _x15 _x2 _x17 _x1 _x8 _x4 _x19 _x14)
  have h2 : ¬ p false 3 6 := fun t => c304 h _x2 _x1 h1 t _x17 _x14
  have h3 : ¬ p false 0 6 := fun t => c334 h t _x2 _x14 _x17 _x8 h1
  have h4 : p false 2 4 := Classical.byContradiction (fun t => c20009 h t h3 h2 _x21 _x12 _x5 _x15 _x2 _x17 _x4 _x19)
  have h5 : ¬ p false 1 4 := fun t => c46 h _x5 _x1 t h4 _x12 _x17
  have h6 : ¬ p false 3 4 := fun t => c18931 h t _x1 _x17 h4 _x5
  exact c15065 h _x15 _x12 h2 h6 h5 h0 _x4 _x19 _x1 _x2 _x17 _x21 _x8
theorem c20011 (_x12 : p false 2 3) (_x5 : p false 0 5) (_x30 : p true 1 4) (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) : False := by
  have h0 : ¬ p false 5 6 := fun t => c20004 h t _x12 _x5 _x15 _x2 _x17 _x1 _x8 _x4 _x19 _x14 _x27 _x34 _x30
  exact c20010 h h0 _x12 _x14 _x5 _x15 _x2 _x17 _x1 _x8 _x4 _x19
theorem c20012 (_x15 : ¬ p false 2 6) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p false 0 4 := fun t => c19977 h t _x19 _x14 _x27 _x34 _x39 _x37
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c19991 h t _x19 _x14 _x27 _x34 _x39 _x37)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h4 : ¬ p true 3 5 := fun t => c19996 h t _x1 h1 h0 _x19 _x14 h3 _x27 _x34 h2 _x39
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p false 0 3 := fun t => c20000 h t _x2 _x14 h5 _x1 h1 h0 _x19
  have h7 : p true 0 3 := Classical.byContradiction (fun t => c3 h h6 t)
  have h8 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h9 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h10 : ¬ p true 0 1 := fun t => c169 h h7 t h2 _x34 h9 _x39
  have h11 : ¬ p true 0 5 := fun t => c699 h t h7 _x39 h9 _x34 h8
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h11)
  have h13 : ¬ p true 2 3 := fun t => c20003 h t h11 h10 h9 h7 h4 h8 _x27 _x34 h2 _x37
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h13)
  exact c20011 h h14 h12 h2 _x15 _x2 h5 _x1 h1 h0 _x19 _x14 _x27 _x34
theorem c20013 (_x13 : p false 2 4) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c46 h _x5 _x1 t _x13 _x12 _x17
  have h1 : ¬ p false 3 4 := fun t => c18931 h t _x1 _x17 _x13 _x5
  exact c1824 h _x4 h0 h1 _x19 _x6 _x11 _x18 _x21
theorem c20014 (_x5 : p false 0 5) (_x12 : p false 2 3) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 6 := fun t => c292 h _x2 _x1 h0 _x17 t _x15
  have h2 : ¬ p false 0 6 := fun t => c278 h t _x1 _x8 _x17 _x14 _x15
  have h3 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 _x8 _x17 t _x15
  have h4 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 _x15 t _x8 _x17
  have h5 : ¬ p false 2 4 := fun t => c20013 h t h4 _x5 _x12 h1 h2 h3 _x17 _x1 _x4 _x19
  have h6 : p false 3 4 := Classical.byContradiction (fun t => c19530 h h4 _x19 _x8 t _x14 _x2 _x17 _x4 _x5 h5 _x12 _x1)
  have h7 : p false 1 4 := Classical.byContradiction (fun t => c1829 h _x4 t h5 _x19 h2 h4 h1 h3)
  exact c18932 h _x17 h6 h7 _x2 _x5
theorem c20015 (_x2 : p false 0 2) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h3 : ¬ p false 0 4 := fun t => c19977 h t _x19 _x14 _x27 _x34 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c19991 h t _x19 _x14 _x27 _x34 _x39 _x37)
  have h5 : ¬ p true 3 5 := fun t => c19996 h t _x1 h4 h3 _x19 _x14 h2 _x27 _x34 h1 _x39
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h8 : ¬ p false 0 3 := fun t => c20000 h t _x2 _x14 h6 _x1 h4 h3 _x19
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : p false 2 6 := Classical.byContradiction (fun t => c20012 h t _x2 _x1 _x19 _x14 _x27 _x34 _x39 _x37)
  have h11 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 h4 h6 t h10
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c521 h h9 t h1 h7 h12 _x39
  have h14 : ¬ p true 2 5 := fun t => c705 h h2 h9 _x39 h12 t _x34
  have h15 : ¬ p true 0 2 := fun t => c641 h h9 t _x34 h7 h12 _x39
  have h16 : ¬ p true 1 3 := fun t => c551 h _x27 h9 t h1 h7 h12
  have h17 : ¬ p true 2 3 := fun t => c671 h _x27 h9 t _x34 h7 h12
  have h18 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h17)
  have h19 : ¬ p false 0 5 := fun t => c20014 h t h18 h10 _x2 h6 _x1 h4 h3 _x19 _x14
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c5 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c579 h h20 h9 _x39 t h1 h7
  have h22 : ¬ p true 2 6 := fun t => c699 h h20 h9 _x39 t _x34 h7
  exact c1199 h h13 h16 h0 h21 h15 h17 h14 h22
theorem c20016 (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x15 : p false 2 6) (_x2 : ¬ p false 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c2 h _x2 t)
  have h2 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h3 : ¬ p true 5 6 := fun t => c637 h h2 h1 _x34 _x37 _x39 t
  have h4 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h3)
  have h5 : ¬ p false 0 3 := fun t => c18985 h h4 t _x1 _x15 _x17
  have h6 : p false 2 4 := Classical.byContradiction (fun t => c19934 h h2 t _x19 _x15 _x17 h4 _x1 _x27 _x34 _x39 _x37)
  have h7 : ¬ p false 3 4 := fun t => c804 h h0 _x8 t h6 _x15 h4
  have h8 : ¬ p false 4 6 := fun t => c18980 h t h4 _x8 h6 _x17
  have h9 : ¬ p false 1 4 := fun t => c816 h t _x8 _x17 h4 _x15 h6
  exact c1013 h _x2 h5 _x5 _x6 h9 h7 _x19 h8
theorem c20017 (_x12 : p false 2 3) (_x5 : p false 0 5) (_x15 : p false 2 6) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p false 3 6 := fun t => c282 h _x5 _x1 _x8 t _x15 _x14
  have h1 : ¬ p false 0 6 := fun t => c278 h t _x1 _x8 _x17 _x14 _x15
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : ¬ p false 5 6 := fun t => c276 h _x5 _x1 _x8 _x12 _x15 t
  have h4 : ¬ p false 1 6 := fun t => c298 h _x5 _x1 t _x15 _x12 _x17
  have h5 : p true 5 6 := Classical.byContradiction (fun t => c21 h h3 t)
  have h6 : ¬ p false 2 4 := fun t => c20013 h t h4 _x5 _x12 h0 h1 h3 _x17 _x1 _x4 _x19
  have h7 : ¬ p true 0 3 := fun t => c641 h t _x23 _x34 h2 h5 _x39
  have h8 : p false 3 4 := Classical.byContradiction (fun t => c1819 h _x4 h6 t _x19 h1 h4 h0 h3)
  have h9 : p false 1 4 := Classical.byContradiction (fun t => c1829 h _x4 t h6 _x19 h1 h4 h0 h3)
  have h10 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h7)
  exact c19031 h h8 h9 _x5 h10 _x14
theorem c20018 (_x33 : p true 2 3) (_x23 : p true 0 2) (_x38 : ¬ p true 3 5) (_x40 : p true 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c651 h _x27 _x23 t _x40 _x37 _x39
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h1 _x37 _x39
  have h3 : ¬ p true 1 3 := fun t => c211 h _x27 _x23 _x34 h1 t _x39
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h5 : ¬ p true 1 6 := fun t => c209 h h4 _x23 _x33 _x39 t h1
  have h6 : ¬ p true 5 6 := fun t => c623 h _x27 _x23 _x33 _x37 _x40 t
  have h7 : ¬ p true 0 5 := fun t => c739 h _x27 t _x40 _x34 _x33 _x39
  have h8 : ¬ p true 0 1 := fun t => c167 h _x27 t h1 _x34 _x33 _x39
  exact c1355 h h8 h2 h3 h5 h7 h0 _x38 h6
theorem c20019 (_x26 : ¬ p true 0 5) (_x21 : p false 5 6) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h3 : ¬ p false 0 4 := fun t => c19977 h t _x19 _x14 _x27 _x34 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c19991 h t _x19 _x14 _x27 _x34 _x39 _x37)
  have h5 : ¬ p true 3 5 := fun t => c19996 h t _x1 h4 h3 _x19 _x14 h2 _x27 _x34 h1 _x39
  have h6 : ¬ p false 0 2 := fun t => c20015 h t _x1 _x19 _x14 _x27 _x34 _x39 _x37
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c20018 h t h7 h5 h0 _x27 _x34 _x39 _x37
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 0 6 := fun t => c274 h t _x1 h4 h9 _x14 _x21
  have h11 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h12 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h13 : ¬ p true 0 3 := fun t => c19970 h h7 t _x26 _x1 h0 _x27 _x34 _x39 _x37
  have h14 : ¬ p false 2 6 := fun t => c276 h h12 _x1 h4 h9 t _x21
  have h15 : ¬ p false 3 6 := fun t => c18897 h t _x21 _x1 h9 h12
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h17 : ¬ p false 1 4 := fun t => c19617 h h14 h9 h10 h3 _x14 h12 _x19 h4 h16 _x1 t
  have h18 : ¬ p false 1 6 := fun t => c18920 h _x21 h16 t h9 h12
  have h19 : p false 3 4 := Classical.byContradiction (fun t => c18910 h h17 h12 h15 h3 h16 t h18 h10 _x19 h4)
  have h20 : p false 2 4 := Classical.byContradiction (fun t => c1831 h h3 h17 t _x19 h10 h18 h14 h15)
  exact c18931 h h19 _x1 h11 h20 h12
theorem c20020 (_x21 : p false 5 6) (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h3 : ¬ p false 0 4 := fun t => c19977 h t _x19 _x14 _x27 _x34 _x39 _x37
  have h4 : p false 1 3 := Classical.byContradiction (fun t => c19991 h t _x19 _x14 _x27 _x34 _x39 _x37)
  have h5 : ¬ p true 3 5 := fun t => c19996 h t _x1 h4 h3 _x19 _x14 h2 _x27 _x34 h1 _x39
  have h6 : ¬ p false 0 2 := fun t => c20015 h t _x1 _x19 _x14 _x27 _x34 _x39 _x37
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c2 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c20018 h t h7 h5 h0 _x27 _x34 _x39 _x37
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h11 : ¬ p false 0 6 := fun t => c274 h t _x1 h4 h9 _x14 _x21
  have h12 : p true 0 5 := Classical.byContradiction (fun t => c20019 h t _x21 _x1 _x19 _x14 _x27 _x34 _x39 _x37)
  have h13 : ¬ p true 2 6 := fun t => c659 h h12 h7 t _x39 _x37 h0
  have h14 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h15 : ¬ p false 0 5 := fun t => c20017 h h9 t h14 h7 h10 _x1 h4 h3 _x19 _x14 _x34 _x39
  exact c20016 h h15 h11 h14 h6 h10 _x1 h4 _x19 _x27 _x34 _x39 _x37
theorem c20021 (_x6 : ¬ p false 0 6) (_x15 : ¬ p false 2 6) (_x5 : p false 0 5) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x1 : p false 0 1) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 1 4 := fun t => c19617 h _x15 _x12 _x6 _x4 _x14 _x5 _x19 _x8 _x3 _x1 t
  have h1 : p false 2 4 := Classical.byContradiction (fun t => c17295 h h0 _x5 t _x3 _x21 _x19 _x14 _x15 _x6 _x4)
  have h2 : ¬ p false 3 4 := fun t => c18931 h t _x1 _x17 h1 _x5
  have h3 : p false 1 6 := Classical.byContradiction (fun t => c20007 h h1 t _x21 _x12 _x5 _x15 _x17 _x1 _x4 _x19 _x14)
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c1823 h _x4 h0 h2 _x19 _x6 _x15 t _x21)
  exact c18888 h h4 _x3 _x14 _x5 h3
theorem c20022 (_x1 : p false 0 1) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 1 3 := Classical.byContradiction (fun t => c19991 h t _x19 _x14 _x27 _x34 _x39 _x37)
  have h2 : ¬ p false 0 4 := fun t => c19977 h t _x19 _x14 _x27 _x34 _x39 _x37
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p true 3 5 := fun t => c19996 h t _x1 h1 h2 _x19 _x14 h4 _x27 _x34 h5 _x39
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p false 0 2 := fun t => c20015 h t _x1 _x19 _x14 _x27 _x34 _x39 _x37
  have h9 : p true 0 2 := Classical.byContradiction (fun t => c2 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c20018 h t h9 h6 h3 _x27 _x34 _x39 _x37
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h12 : ¬ p false 5 6 := fun t => c20020 h t _x1 _x19 _x14 _x27 _x34 _x39 _x37
  have h13 : p true 5 6 := Classical.byContradiction (fun t => c21 h h12 t)
  have h14 : ¬ p true 0 3 := fun t => c641 h t h9 _x34 h3 h13 _x39
  have h15 : ¬ p true 0 5 := fun t => c637 h t h9 _x34 _x37 _x39 h13
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h14)
  have h17 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h18 : ¬ p false 2 6 := fun t => c20017 h h11 h17 t h9 h7 _x1 h1 h2 _x19 _x14 _x34 _x39
  have h19 : p false 0 6 := Classical.byContradiction (fun t => c20021 h t h18 h17 h16 h12 h11 h7 _x1 h1 h2 _x19 _x14)
  have h20 : ¬ p false 1 6 := fun t => c18887 h h19 h11 t h17 h7
  have h21 : ¬ p false 3 6 := fun t => c18915 h t h19 _x14 h1 h17
  have h22 : ¬ p false 2 4 := fun t => c20007 h t h20 h12 h11 h17 h18 h7 _x1 h2 _x19 _x14
  have h23 : p false 1 4 := Classical.byContradiction (fun t => c1827 h h2 t h22 _x19 h20 h18 h21 h12)
  have h24 : p false 3 4 := Classical.byContradiction (fun t => c1817 h h2 h22 t _x19 h20 h18 h21 h12)
  exact c14313 h h23 h3 _x39 _x14 _x1 h16 h17 h4 h13 h0 h24
theorem c20023 (_x5 : p false 0 5) (_x15 : p false 2 6) (_x11 : p false 1 6) (_x23 : p true 0 2) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : ¬ p false 0 2 := fun t => c338 h _x5 t _x15 _x11 _x8 _x17
  have h3 : ¬ p false 0 6 := fun t => c18887 h t _x12 _x11 _x5 _x17
  have h4 : ¬ p false 0 3 := fun t => c352 h _x5 t _x8 _x11 _x15 _x14
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h h4 t)
  have h6 : ¬ p true 5 6 := fun t => c641 h h5 _x23 _x34 h1 t _x39
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : p false 4 6 := Classical.byContradiction (fun t => c17491 h h4 h2 _x19 h7 _x14 _x11 _x1 h3 _x17 t _x8 _x15)
  have h9 : ¬ p false 3 4 := fun t => c18890 h h0 h8 _x12 h7 t
  exact c17061 h _x17 h9 _x19 h2 h4 h8 _x14 _x11 h3 _x15 _x8 _x1
theorem c20024 (_x23 : p true 0 2) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h2 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p true 1 6 := fun t => c185 h _x23 h1 t _x39 _x37 _x34
  have h5 : ¬ p true 2 6 := fun t => c173 h _x23 h1 h3 _x37 _x39 t
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h4)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h5)
  have h8 : ¬ p false 0 5 := fun t => c20023 h t h7 h6 _x23 _x17 _x12 _x1 _x8 _x19 _x14 _x34 _x39
  have h9 : p true 0 5 := Classical.byContradiction (fun t => c5 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c637 h h9 _x23 _x34 _x37 _x39 t
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : p false 2 4 := Classical.byContradiction (fun t => c17568 h h11 h6 _x19 h7 _x8 t _x14 _x17 h8)
  have h13 : ¬ p false 3 4 := fun t => c804 h h0 _x8 t h12 h7 h11
  have h14 : ¬ p false 4 6 := fun t => c18980 h t h11 _x8 h12 _x17
  have h15 : ¬ p false 1 4 := fun t => c816 h t _x8 _x17 h11 h7 h12
  have h16 : ¬ p false 0 6 := fun t => c19821 h _x1 h13 t h14 _x14 _x17 _x23 _x34 h2 h7 _x39 _x37
  have h17 : p false 0 3 := Classical.byContradiction (fun t => c1018 h _x1 t h8 h16 h15 h13 _x19 h14)
  have h18 : p false 0 2 := Classical.byContradiction (fun t => c1023 h _x1 t h8 h16 h15 h13 _x19 h14)
  exact c344 h h17 h18 h7 h11 h0 _x8
theorem c20025 (_x26 : p true 0 5) (_x2 : p false 0 2) (_x12 : p false 2 3) (_x1 : ¬ p false 0 1) (_x8 : p false 1 3) (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h4 : ¬ p true 3 5 := fun t => c519 h _x27 h3 h2 h1 t _x39
  have h5 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h4)
  have h6 : ¬ p true 5 6 := fun t => c517 h _x26 h3 h2 _x37 _x39 t
  have h7 : ¬ p true 1 6 := fun t => c539 h _x26 h3 t _x39 _x37 h1
  have h8 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h10 : ¬ p false 0 5 := fun t => c324 h t _x2 _x12 _x8 h9 h8
  have h11 : ¬ p false 0 6 := fun t => c18976 h h8 t h5 _x2 _x8
  have h12 : ¬ p false 0 3 := fun t => c336 h t _x2 _x14 h8 h9 _x8
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c17382 h h1 _x2 t h11 _x8 _x1)
  have h14 : ¬ p false 2 4 := fun t => c15196 h t h9 h0 h8 _x14 _x19 _x1 _x2 h13 h12 _x27 h2 _x8
  exact c17568 h h8 h9 _x19 h13 _x8 h14 _x14 h5 h10
theorem c20026 (_x24 : p true 0 3) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x38 : ¬ p true 3 5) (_x28 : ¬ p true 1 2) (_x33 : ¬ p true 2 3) (_x22 : p true 0 1) (_x40 : p true 4 5) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 5 6 := fun t => c521 h _x24 _x22 _x30 _x40 t _x39
  have h2 : ¬ p true 2 6 := fun t => c169 h _x24 _x22 _x30 _x34 t _x39
  exact c1555 h _x23 _x28 _x33 h2 _x26 h0 _x38 h1
theorem c20027 (_x13 : ¬ p false 2 4) (_x21 : ¬ p false 5 6) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 3 4 := Classical.byContradiction (fun t => c1819 h _x4 _x13 t _x19 _x6 _x11 _x18 _x21)
  have h1 : p false 1 4 := Classical.byContradiction (fun t => c1829 h _x4 t _x13 _x19 _x6 _x11 _x18 _x21)
  exact c18932 h _x17 h0 h1 _x2 _x5
theorem c20028 (_x15 : p false 2 6) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x2 : p false 0 2) (_x17 : p false 3 5) (_x12 : p false 2 3) (_x8 : p false 1 3) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 _x15 t _x8 _x17
  have h2 : ¬ p false 0 6 := fun t => c372 h t _x5 h0 _x8 _x12 _x15
  have h3 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 _x15 t _x8 h0
  have h4 : ¬ p false 5 6 := fun t => c344 h _x3 _x2 _x15 t h0 _x8
  have h5 : p false 2 4 := Classical.byContradiction (fun t => c20027 h t h4 h3 h2 h1 _x5 _x2 _x17 _x4 _x19)
  have h6 : ¬ p false 1 4 := fun t => c90 h _x5 _x2 h5 t _x8 _x17
  have h7 : ¬ p false 3 4 := fun t => c18922 h h0 t h5 _x3 _x5
  exact c18910 h h6 _x5 h3 _x4 _x3 h7 h1 h2 _x19 _x8
theorem c20029 (_x19 : ¬ p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : p true 4 5 := Classical.byContradiction (fun t => c19 h _x19 t)
  have h4 : ¬ p false 0 4 := fun t => c19977 h t _x19 _x14 _x27 _x34 _x39 _x37
  have h5 : p false 1 3 := Classical.byContradiction (fun t => c19991 h t _x19 _x14 _x27 _x34 _x39 _x37)
  have h6 : ¬ p false 0 1 := fun t => c20022 h t _x19 _x14 _x27 _x34 _x39 _x37
  have h7 : p true 0 1 := Classical.byContradiction (fun t => c1 h h6 t)
  have h8 : ¬ p true 2 3 := fun t => c167 h _x27 h7 h2 _x34 t _x39
  have h9 : ¬ p true 1 2 := fun t => c147 h _x27 h7 t _x34 _x37 _x39
  have h10 : ¬ p true 3 5 := fun t => c519 h _x27 h7 h2 h3 t _x39
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h12 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h10)
  have h13 : ¬ p true 0 2 := fun t => c20024 h t h12 h11 h6 h5 _x19 _x14 _x34 _x39 _x37
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h13)
  have h15 : ¬ p true 0 5 := fun t => c20025 h t h14 h11 h6 h5 _x19 _x14 _x27 _x39 _x37
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p true 0 3 := fun t => c20026 h t h15 h13 h10 h9 h8 h7 h3 _x34 h2 _x39
  have h18 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h17)
  have h19 : ¬ p false 2 6 := fun t => c20028 h t h18 h16 h14 h12 h11 h5 h4 _x19
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : p false 0 6 := Classical.byContradiction (fun t => c17367 h _x19 h19 t h5 h6)
  have h22 : ¬ p false 1 4 := fun t => c19520 h _x14 h18 h1 h12 h5 h14 h7 _x34 h20 t _x37
  have h23 : ¬ p false 1 6 := fun t => c18887 h h21 h11 t h16 h12
  have h24 : ¬ p false 5 6 := fun t => c18977 h h0 t h21 h18 h11
  have h25 : ¬ p false 3 6 := fun t => c19013 h h0 h21 t h12 h14
  have h26 : p false 2 4 := Classical.byContradiction (fun t => c1827 h h4 h22 t _x19 h23 h19 h25 h24)
  have h27 : p false 3 4 := Classical.byContradiction (fun t => c15005 h h23 h19 h0 t _x19 h4 _x14 h24 h14 h22 h5)
  exact c18922 h h0 h27 h26 h18 h16
theorem c20030 (_x21 : ¬ p false 5 6) (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c17372 h _x21 _x16 h0 _x13 _x9 _x3 _x2 _x14 _x15 t _x4)
  have h2 : ¬ p false 1 6 := fun t => c18887 h h1 _x12 t _x5 _x17
  have h3 : ¬ p false 3 6 := fun t => c19013 h h0 h1 t _x17 _x2
  exact c1832 h _x4 _x9 _x13 _x16 h2 _x15 h3 _x21
theorem c20031 (_x15 : ¬ p false 2 6) (_x3 : p false 0 3) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c18921 h _x3 t _x8 _x19 _x5
  have h2 : ¬ p false 1 4 := fun t => c82 h _x5 _x2 _x12 _x8 t _x19
  have h3 : ¬ p false 3 4 := fun t => c18933 h _x5 t _x2 _x8 _x19
  have h4 : ¬ p false 0 4 := fun t => c84 h t _x2 _x12 _x8 h0 _x19
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c20030 h t _x15 h1 _x3 _x17 h2 h3 _x5 h4 _x12 _x2 _x14)
  have h6 : ¬ p false 3 6 := fun t => c18917 h _x5 t _x2 _x8 h5
  have h7 : ¬ p false 0 6 := fun t => c18976 h h5 t _x17 _x2 _x8
  exact c17192 h _x3 h2 _x17 h6 _x19 h0 _x2 _x15 h7 h4 _x8
theorem c20032 (_x3 : p false 0 3) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 1 4 := fun t => c82 h _x5 _x2 _x12 _x8 t _x19
  have h2 : ¬ p false 3 4 := fun t => c18933 h _x5 t _x2 _x8 _x19
  have h3 : ¬ p false 0 4 := fun t => c84 h t _x2 _x12 _x8 h0 _x19
  have h4 : ¬ p false 2 4 := fun t => c18921 h _x3 t _x8 _x19 _x5
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c20031 h t _x3 _x17 _x5 _x12 _x2 _x8 _x19 _x14)
  have h6 : ¬ p false 1 6 := fun t => c338 h _x5 _x2 h5 t _x8 _x17
  have h7 : ¬ p false 0 6 := fun t => c372 h t _x5 h0 _x8 _x12 h5
  have h8 : ¬ p false 3 6 := fun t => c342 h _x5 _x2 h5 t _x8 h0
  have h9 : ¬ p false 5 6 := fun t => c344 h _x3 _x2 h5 t h0 _x8
  exact c1834 h h3 h1 h4 h2 h7 h6 h8 h9
theorem c20033 (_x21 : ¬ p false 5 6) (_x33 : ¬ p true 2 3) (_x18 : ¬ p false 3 6) (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x24 : p true 0 3) (_x26 : ¬ p true 0 5) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p true 1 6 := Classical.byContradiction (fun t => c11 h _x11 t)
  have h3 : ¬ p true 1 2 := fun t => c247 h _x25 _x24 _x39 h2 t _x34
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h6 : ¬ p false 1 4 := fun t => c82 h h5 h4 _x12 _x8 t _x19
  have h7 : ¬ p false 3 4 := fun t => c18933 h h5 t h4 _x8 _x19
  have h8 : ¬ p false 0 4 := fun t => c84 h t h4 _x12 _x8 h0 _x19
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h10 : p false 2 4 := Classical.byContradiction (fun t => c1834 h h8 h6 t h7 _x6 _x11 _x18 _x21)
  have h11 : ¬ p true 3 5 := fun t => c577 h _x25 _x24 t h9 h2 _x30
  have h12 : ¬ p false 0 1 := fun t => c34 h h5 t _x8 _x12 h10 _x19
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c1 h h12 t)
  have h14 : ¬ p true 4 5 := fun t => c521 h _x24 h13 _x30 t h9 _x39
  have h15 : ¬ p true 2 6 := fun t => c169 h _x24 h13 _x30 _x34 t _x39
  exact c1556 h _x23 h3 _x33 h15 _x26 h1 h11 h14
theorem c20034 (_x38 : ¬ p true 3 5) (_x22 : p true 0 1) (_x33 : ¬ p true 2 3) (_x28 : ¬ p true 1 2) (_x24 : p true 0 3) (_x26 : ¬ p true 0 5) (_x23 : ¬ p true 0 2) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 6 := fun t => c169 h _x24 _x22 _x30 _x34 t _x39
  have h2 : ¬ p true 4 5 := fun t => c20026 h _x24 _x26 _x23 _x38 _x28 _x33 _x22 t _x34 _x30 _x39
  exact c1556 h _x23 _x28 _x33 h1 _x26 h0 _x38 h2
theorem c20035 (_x15 : p false 2 6) (_x24 : p true 0 3) (_x17 : p false 3 5) (_x26 : ¬ p true 0 5) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p false 1 6 := fun t => c338 h h2 h3 _x15 t _x8 _x17
  have h7 : ¬ p false 0 6 := fun t => c372 h t h2 h0 _x8 _x12 _x15
  have h8 : ¬ p false 3 6 := fun t => c342 h h2 h3 _x15 t _x8 h0
  have h9 : p true 1 6 := Classical.byContradiction (fun t => c11 h h6 t)
  have h10 : ¬ p true 1 2 := fun t => c247 h h4 _x24 _x39 h9 t _x34
  have h11 : ¬ p true 2 3 := fun t => c239 h _x27 _x24 t _x34 h5 h9
  have h12 : p false 5 6 := Classical.byContradiction (fun t => c20033 h t h11 h8 h7 h6 _x24 _x26 _x12 _x23 _x8 _x19 h4 _x34 h5 _x39)
  have h13 : ¬ p false 0 1 := fun t => c280 h h3 t _x8 _x17 h12 _x15
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 2 6 := fun t => c169 h _x24 h14 h5 _x34 t _x39
  have h16 : p true 3 5 := Classical.byContradiction (fun t => c20034 h t h14 h11 h10 _x24 _x26 _x23 _x34 h5 _x39)
  have h17 : ¬ p true 4 5 := fun t => c519 h _x27 h14 h5 t h16 _x39
  have h18 : ¬ p true 5 6 := fun t => c515 h _x27 h14 h5 _x37 h16 t
  exact c1554 h _x23 h10 h11 h15 _x26 h1 h17 h18
theorem c20036 (_x6 : ¬ p false 0 6) (_x21 : ¬ p false 5 6) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x15 : ¬ p false 2 6) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x4 : ¬ p false 0 4) (_x2 : p false 0 2) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 6 := Classical.byContradiction (fun t => c1835 h _x4 _x9 _x13 _x16 _x6 t _x15 _x21)
  have h1 : p false 3 6 := Classical.byContradiction (fun t => c1833 h _x4 _x9 _x13 _x16 _x6 _x15 t _x21)
  exact c304 h _x2 _x1 h0 h1 _x17 _x14
theorem c20037 (_x17 : p false 3 5) (_x26 : ¬ p true 0 5) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h4 : ¬ p false 1 4 := fun t => c82 h h3 h2 _x12 _x8 t h1
  have h5 : ¬ p false 3 4 := fun t => c18933 h h3 t h2 _x8 h1
  have h6 : ¬ p false 0 4 := fun t => c84 h t h2 _x12 _x8 h0 h1
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p false 0 3 := fun t => c20032 h t _x17 h3 _x12 h2 _x8 h1 _x14
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p false 2 6 := fun t => c20035 h t h9 _x17 _x26 _x12 _x23 _x8 h1 _x27 _x34 _x39 _x37
  have h11 : p true 2 6 := Classical.byContradiction (fun t => c15 h h10 t)
  have h12 : ¬ p true 0 1 := fun t => c169 h h9 t h7 _x34 h11 _x39
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 2 4 := fun t => c34 h h3 h13 _x8 _x12 t h1
  have h15 : ¬ p false 5 6 := fun t => c15167 h _x12 h0 _x17 h3 h10 h6 h2 t h13 h1 h14 _x8
  have h16 : p false 0 6 := Classical.byContradiction (fun t => c20036 h t h15 h14 h13 h10 _x17 h4 h5 h6 h2 _x14)
  have h17 : ¬ p false 1 6 := fun t => c18887 h h16 _x12 t h3 _x17
  have h18 : ¬ p false 3 6 := fun t => c19013 h h0 h16 t _x17 h2
  exact c12560 h h15 h17 _x17 h18 h10 h5 h4 h6 h2 h13 _x8
theorem c20038 (_x15 : ¬ p false 2 6) (_x13 : ¬ p false 2 4) (_x1 : p false 0 1) (_x24 : p true 0 3) (_x38 : p true 3 5) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x5 : p false 0 5) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x34 : p true 2 4) : False := by
  have h0 : p true 2 6 := Classical.byContradiction (fun t => c15 h _x15 t)
  have h1 : ¬ p true 5 6 := fun t => c697 h _x25 _x24 _x38 t h0 _x34
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h1)
  have h3 : ¬ p false 0 6 := fun t => c274 h t _x1 _x8 _x12 _x14 h2
  have h4 : ¬ p false 1 6 := fun t => c324 h _x5 _x2 _x12 _x8 t h2
  have h5 : ¬ p false 3 6 := fun t => c18897 h t h2 _x1 _x12 _x5
  exact c1836 h _x4 _x9 _x13 _x16 h3 h4 _x15 h5
theorem c20039 (_x1 : p false 0 1) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x38 : p true 3 5) (_x5 : p false 0 5) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p false 1 4 := fun t => c82 h _x5 h1 _x12 _x8 t _x19
  have h3 : ¬ p false 3 4 := fun t => c18933 h _x5 t h1 _x8 _x19
  have h4 : ¬ p false 0 4 := fun t => c84 h t h1 _x12 _x8 h0 _x19
  have h5 : ¬ p false 2 4 := fun t => c34 h _x5 _x1 _x8 _x12 t _x19
  have h6 : p false 2 6 := Classical.byContradiction (fun t => c20038 h t h5 _x1 _x24 _x38 h2 h3 _x5 h4 _x12 h1 _x8 _x14 _x25 _x34)
  have h7 : ¬ p false 4 6 := fun t => c798 h h0 _x8 _x12 h6 t _x19
  have h8 : ¬ p false 5 6 := fun t => c276 h _x5 _x1 _x8 _x12 h6 t
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c21 h h8 t)
  have h11 : ¬ p true 2 6 := fun t => c697 h _x25 _x24 _x38 h10 t _x34
  have h12 : ¬ p true 1 6 := fun t => c577 h _x25 _x24 _x38 h10 t _x30
  have h13 : p true 0 1 := Classical.byContradiction (fun t => c19992 h h10 h11 h12 _x23 t _x35 _x38 _x25 _x27 _x34 _x30)
  exact c525 h _x24 h13 _x30 h9 h10 _x38
theorem c20040 (_x24 : p true 0 3) (_x26 : ¬ p true 0 5) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h2 : ¬ p false 3 5 := fun t => c20037 h t _x26 _x12 _x23 _x8 _x14 _x27 _x34 _x39 _x37
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h2 t)
  have h4 : ¬ p true 2 5 := fun t => c711 h _x27 h1 _x34 t h3 _x39
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p false 0 1 := fun t => c20039 h t _x24 h4 h3 h5 _x12 _x23 _x8 h6 _x14 h1 _x27 _x34 h7
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c1 h h8 t)
  have h10 : ¬ p true 2 3 := fun t => c167 h _x27 h9 h7 _x34 t _x39
  have h11 : ¬ p true 1 2 := fun t => c147 h _x27 h9 t _x34 _x37 _x39
  have h12 : ¬ p true 2 6 := fun t => c169 h _x24 h9 h7 _x34 t _x39
  have h13 : ¬ p true 4 5 := fun t => c519 h _x27 h9 h7 t h3 _x39
  have h14 : ¬ p true 5 6 := fun t => c515 h _x27 h9 h7 _x37 h3 t
  exact c1554 h _x23 h11 h10 h12 _x26 h0 h13 h14
theorem c20041 (_x26 : ¬ p true 0 5) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p false 0 4 := fun t => c84 h t h2 _x12 _x8 h0 h1
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h6 : ¬ p false 3 4 := fun t => c18933 h h5 t h2 _x8 h1
  have h7 : ¬ p false 1 4 := fun t => c82 h h5 h2 _x12 _x8 t h1
  have h8 : ¬ p false 3 5 := fun t => c20037 h t _x26 _x12 _x23 _x8 _x14 _x27 _x34 _x39 _x37
  have h9 : p true 3 5 := Classical.byContradiction (fun t => c17 h h8 t)
  have h10 : ¬ p true 0 3 := fun t => c20040 h t _x26 _x12 _x23 _x8 _x14 _x27 _x34 _x39 _x37
  have h11 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h10)
  have h12 : ¬ p false 2 4 := fun t => c18921 h h11 t _x8 h1 h5
  have h13 : ¬ p false 0 1 := fun t => c18896 h h0 h5 h11 h2 _x8 _x14 _x12 t
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c1 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c515 h _x27 h14 h4 _x37 h9 t
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  have h17 : ¬ p false 1 6 := fun t => c324 h h5 h2 _x12 _x8 t h16
  have h18 : ¬ p false 2 6 := fun t => c18940 h h11 h16 t _x8 h5
  have h19 : ¬ p false 3 6 := fun t => c18917 h h5 t h2 _x8 h16
  have h20 : ¬ p false 0 6 := fun t => c322 h t h2 _x12 _x8 h0 h16
  exact c1836 h h3 h7 h12 h6 h20 h17 h18 h19
theorem c20042 (_x21 : p false 5 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 6 := fun t => c322 h t _x2 _x12 _x8 h0 _x21
  have h2 : ¬ p false 2 6 := fun t => c344 h _x3 _x2 t _x21 h0 _x8
  have h3 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 _x14 _x21 t _x8
  have h4 : ¬ p false 3 6 := fun t => c18982 h h0 _x3 t _x21 _x2
  exact c1836 h _x4 _x9 _x13 _x16 h1 h3 h2 h4
theorem c20043 (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x13 : ¬ p false 2 4) (_x16 : ¬ p false 3 4) (_x3 : p false 0 3) (_x4 : ¬ p false 0 4) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 5 6 := fun t => c20042 h t _x9 _x13 _x16 _x3 _x4 _x12 _x2 _x8 _x14
  have h2 : p false 0 6 := Classical.byContradiction (fun t => c17372 h h1 _x16 h0 _x13 _x9 _x3 _x2 _x14 _x15 t _x4)
  have h3 : ¬ p false 3 6 := fun t => c330 h h2 _x2 _x14 h0 _x8 t
  have h4 : ¬ p false 1 6 := fun t => c358 h h2 _x3 _x12 _x14 h0 t
  exact c1832 h _x4 _x9 _x13 _x16 h4 _x15 h3 h1
theorem c20044 (_x3 : p false 0 3) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 5 := Classical.byContradiction (fun t => c20041 h t _x12 _x23 _x8 _x14 _x27 _x34 _x39 _x37)
  have h2 : ¬ p true 2 5 := fun t => c733 h _x27 h1 t _x34 _x37 _x39
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 0 4 := fun t => c84 h t h4 _x12 _x8 h0 h3
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p false 3 4 := fun t => c18952 h h0 t h3 h4 _x3
  have h9 : ¬ p false 2 4 := fun t => c96 h _x3 h4 t h3 h0 _x8
  have h10 : ¬ p false 1 4 := fun t => c104 h _x3 h4 _x14 h3 t _x8
  have h11 : ¬ p false 5 6 := fun t => c20042 h t h10 h9 h8 _x3 h5 _x12 h4 _x8 _x14
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 1 := fun t => c517 h h1 t h7 _x37 _x39 h12
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h13)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c20043 h t h10 h9 h8 _x3 h5 _x12 h4 _x8 _x14)
  have h16 : ¬ p false 0 6 := fun t => c350 h t _x3 _x8 h0 _x14 h15
  have h17 : ¬ p false 3 6 := fun t => c288 h _x3 h14 h0 _x14 h15 t
  have h18 : p false 1 6 := Classical.byContradiction (fun t => c1834 h h5 h10 h9 h8 h16 t h17 h11)
  have h19 : ¬ p false 3 5 := fun t => c340 h _x3 h4 h15 h18 h0 t
  have h20 : p true 3 5 := Classical.byContradiction (fun t => c17 h h19 t)
  have h21 : ¬ p true 1 6 := fun t => c593 h h1 h6 h7 t _x39 h20
  have h22 : ¬ p true 2 6 := fun t => c737 h _x27 h1 h20 _x37 _x34 t
  exact c19992 h h12 h22 h21 _x23 h13 h2 h20 h6 _x27 _x34 h7
theorem c20045 (_x42 : p true 5 6) (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x25 : p true 0 4) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p true 2 6 := fun t => c685 h _x26 _x24 _x37 _x34 t _x42
  have h4 : ¬ p true 0 1 := fun t => c517 h _x26 t h2 _x37 _x39 _x42
  have h5 : ¬ p true 2 3 := fun t => c709 h _x26 _x25 _x34 t _x39 _x42
  have h6 : ¬ p true 1 6 := fun t => c565 h _x26 _x24 _x37 h2 t _x42
  exact c1199 h h4 h1 h0 h6 _x23 h5 _x35 h3
theorem c20046 (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x15 : p false 2 6) (_x21 : p false 5 6) (_x26 : p true 0 5) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 5 := fun t => c733 h _x27 _x26 t _x34 _x37 _x39
  have h2 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h7 : ¬ p false 3 5 := fun t => c280 h h3 h6 _x8 t _x21 _x15
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h7 t)
  have h9 : ¬ p true 1 6 := fun t => c593 h _x26 h4 h5 t _x39 h8
  have h10 : ¬ p true 2 6 := fun t => c737 h _x27 _x26 h8 _x37 _x34 t
  have h11 : ¬ p true 2 3 := fun t => c735 h _x27 _x26 h8 t _x34 _x41
  exact c1199 h _x22 h2 h0 h9 _x23 h11 h1 h10
theorem c20047 (_x15 : p false 2 6) (_x3 : ¬ p false 0 3) (_x26 : p true 0 5) (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 1 5 := fun t => c19482 h t
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h4 : ¬ p true 2 5 := fun t => c733 h _x27 _x26 t _x34 _x37 _x39
  have h5 : p true 0 3 := Classical.byContradiction (fun t => c3 h _x3 t)
  have h6 : ¬ p true 5 6 := fun t => c20045 h t h5 h4 _x26 _x23 h3 _x34 _x39 _x37
  have h7 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h6)
  have h8 : ¬ p false 0 6 := fun t => c322 h t h2 _x12 _x8 h0 h7
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : ¬ p false 4 6 := fun t => c798 h h0 _x8 _x12 _x15 t _x19
  have h11 : p true 4 6 := Classical.byContradiction (fun t => c20 h h10 t)
  have h12 : ¬ p false 3 4 := fun t => c18989 h h7 t _x19 _x15 _x8
  have h13 : ¬ p false 1 4 := fun t => c800 h t _x8 _x12 _x15 h7 _x19
  have h14 : p true 0 1 := Classical.byContradiction (fun t => c20046 h t h11 _x15 h7 _x26 _x23 _x8 _x27 _x34 _x39 _x37)
  have h15 : ¬ p true 2 3 := fun t => c167 h _x27 h14 h9 _x34 t _x39
  have h16 : ¬ p true 1 2 := fun t => c147 h _x27 h14 t _x34 _x37 _x39
  have h17 : ¬ p true 2 6 := fun t => c169 h h5 h14 h9 _x34 t _x39
  have h18 : ¬ p true 3 5 := fun t => c523 h _x26 h14 h9 h11 _x39 t
  have h19 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h18)
  have h20 : p true 4 5 := Classical.byContradiction (fun t => c1552 h _x23 h16 h15 h17 h1 h18 t h6)
  have h21 : ¬ p false 0 1 := fun t => c280 h h2 t _x8 h19 h7 _x15
  have h22 : ¬ p true 1 6 := fun t => c539 h _x26 h14 t _x39 _x37 h20
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h22)
  have h24 : ¬ p false 2 4 := fun t => c790 h h23 _x8 _x12 t _x19 h7
  have h25 : ¬ p false 0 5 := fun t => c338 h t h2 _x15 h23 _x8 h19
  exact c1020 h h21 _x3 h25 h8 h13 h24 h12 h10
theorem c20048 (_x12 : p false 2 3) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p false 0 4 := fun t => c84 h t h1 _x12 _x8 h0 h2
  have h6 : p true 0 5 := Classical.byContradiction (fun t => c20041 h t _x12 _x23 _x8 _x14 _x27 _x34 _x39 _x37)
  have h7 : ¬ p true 2 5 := fun t => c733 h _x27 h6 t _x34 _x37 _x39
  have h8 : ¬ p false 0 3 := fun t => c20044 h t _x12 _x23 _x8 _x14 _x27 _x34 _x39 _x37
  have h9 : p true 0 3 := Classical.byContradiction (fun t => c3 h h8 t)
  have h10 : ¬ p true 5 6 := fun t => c20045 h t h9 h7 h6 _x23 h3 _x34 _x39 _x37
  have h11 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h10)
  have h12 : ¬ p false 0 6 := fun t => c322 h t h1 _x12 _x8 h0 h11
  have h13 : ¬ p false 2 6 := fun t => c20047 h t h8 h6 _x12 _x23 _x8 h2 _x27 _x34 _x39 _x37
  have h14 : p true 2 6 := Classical.byContradiction (fun t => c15 h h13 t)
  have h15 : ¬ p true 3 5 := fun t => c713 h h6 h3 _x34 h14 _x39 t
  have h16 : ¬ p true 0 1 := fun t => c169 h h9 t h4 _x34 h14 _x39
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h15)
  have h18 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h16)
  have h19 : ¬ p false 1 6 := fun t => c308 h h1 h18 t h11 h17 _x12
  have h20 : ¬ p false 2 4 := fun t => c44 h h1 h18 _x8 h17 h2 t
  have h21 : ¬ p false 3 4 := fun t => c40 h h1 h18 _x8 t h2 _x14
  have h22 : ¬ p false 1 4 := fun t => c56 h h1 h18 t h2 h17 _x12
  have h23 : ¬ p false 3 6 := fun t => c284 h h1 h18 _x8 t h11 _x14
  exact c1836 h h5 h22 h20 h21 h12 h19 h13 h23
theorem c20049 (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x35 : ¬ p true 2 5) (_x29 : ¬ p true 1 3) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h2 : ¬ p false 3 6 := fun t => c284 h _x2 h1 _x8 t _x21 _x14
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p true 1 6 := Classical.byContradiction (fun t => c1352 h _x22 _x28 _x29 t _x35 _x38 _x40 _x42)
  have h5 : ¬ p false 0 4 := fun t => c18992 h t h3 _x8 _x19 _x2
  have h6 : ¬ p false 2 6 := fun t => c280 h _x2 h1 _x8 h3 _x21 t
  have h7 : ¬ p false 0 6 := fun t => c18976 h _x21 t h3 _x2 _x8
  have h8 : ¬ p true 0 3 := fun t => c239 h _x27 t _x33 _x34 _x30 h4
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h8)
  have h10 : ¬ p false 1 4 := fun t => c104 h h9 _x2 _x14 _x19 t _x8
  exact c17192 h h9 h10 h3 h2 _x19 h0 _x2 h6 h7 h5 _x8
theorem c20050 (_x26 : p true 0 5) (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p false 2 3 := fun t => c20048 h t _x23 _x8 _x14 _x27 _x34 _x39 _x37
  have h2 : p true 2 3 := Classical.byContradiction (fun t => c12 h h1 t)
  have h3 : ¬ p true 0 1 := fun t => c167 h _x27 t h0 _x34 h2 _x39
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h6 : ¬ p true 1 2 := fun t => c251 h _x27 h5 h0 t h2 _x39
  have h7 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h9 : ¬ p true 1 3 := fun t => c10284 h _x26 t
  have h10 : ¬ p true 2 5 := fun t => c733 h _x27 _x26 t _x34 _x37 _x39
  have h11 : ¬ p true 4 5 := fun t => c739 h _x27 _x26 t _x34 h2 _x39
  have h12 : p true 3 5 := Classical.byContradiction (fun t => c20049 h t h11 h10 h9 _x42 _x21 h6 h3 h2 h7 _x8 h8 _x14 _x27 _x34 h0)
  have h13 : ¬ p true 1 6 := fun t => c593 h _x26 h5 h0 t _x39 h12
  have h14 : ¬ p true 4 6 := fun t => c735 h _x27 _x26 h12 h2 _x34 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h16 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h14)
  exact c424 h h7 h4 h15 h16 h8 _x14
theorem c20052 (_x3 : p false 0 3) (_x18 : ¬ p false 3 6) (_x21 : p false 5 6) (_x16 : ¬ p false 3 4) (_x2 : p false 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : ¬ p false 2 4 := fun t => c96 h _x3 _x2 t _x19 h0 _x8
  have h3 : ¬ p false 1 4 := fun t => c104 h _x3 _x2 _x14 _x19 t _x8
  have h4 : ¬ p false 2 6 := fun t => c344 h _x3 _x2 t _x21 h0 _x8
  have h5 : ¬ p false 1 6 := fun t => c336 h _x3 _x2 _x14 _x21 t _x8
  have h6 : ¬ p false 0 6 := fun t => c18974 h _x21 t _x14 _x8 _x3
  exact c1836 h h1 h3 h2 _x16 h6 h5 h4 _x18
theorem c20053 (_x40 : ¬ p true 4 5) (_x29 : ¬ p true 1 3) (_x26 : ¬ p true 0 5) (_x42 : ¬ p true 5 6) (_x32 : ¬ p true 1 6) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : p true 2 5 := Classical.byContradiction (fun t => c1354 h _x22 _x28 _x29 _x32 _x26 t _x40 _x42)
  have h1 : p true 3 5 := Classical.byContradiction (fun t => c1353 h _x22 _x28 _x29 _x32 _x26 t _x40 _x42)
  exact c711 h _x27 _x25 _x34 h0 h1 _x39
theorem c20054 (_x42 : ¬ p true 5 6) (_x21 : p false 5 6) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p false 2 3 := fun t => c20048 h t _x23 _x8 _x14 _x27 _x34 _x39 _x37
  have h3 : p true 2 3 := Classical.byContradiction (fun t => c12 h h2 t)
  have h4 : ¬ p true 0 1 := fun t => c167 h _x27 t h1 _x34 h3 _x39
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h4)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h7 : ¬ p false 3 4 := fun t => c40 h h0 h5 _x8 t h6 _x14
  have h8 : ¬ p false 3 6 := fun t => c284 h h0 h5 _x8 t _x21 _x14
  have h9 : ¬ p false 0 3 := fun t => c20052 h t h8 _x21 h7 h0 _x8 h6 _x14
  have h10 : p true 0 3 := Classical.byContradiction (fun t => c3 h h9 t)
  have h11 : ¬ p true 1 6 := fun t => c239 h _x27 h10 h3 _x34 h1 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h13 : ¬ p false 2 4 := fun t => c428 h h0 h5 h12 _x21 h6 t
  have h14 : ¬ p false 4 6 := fun t => c424 h h0 h5 h12 t h6 _x14
  have h15 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h16 : ¬ p true 1 2 := fun t => c251 h _x27 h15 h1 t h3 _x39
  have h17 : ¬ p true 0 5 := fun t => c20050 h t _x42 _x21 _x23 _x8 _x14 _x27 _x34 _x39 _x37
  have h18 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h17)
  have h19 : ¬ p false 2 6 := fun t => c18491 h t _x21 h18 _x8 h9 h12 h14 h13 h0 h6
  have h20 : p true 2 6 := Classical.byContradiction (fun t => c15 h h19 t)
  have h21 : ¬ p true 1 3 := fun t => c18613 h h9 h1 h20 t _x34
  have h22 : p true 4 5 := Classical.byContradiction (fun t => c20053 h t h21 h17 _x42 h11 h16 h4 h15 _x27 _x34 _x39)
  have h23 : ¬ p true 3 5 := fun t => c695 h _x27 h10 t h22 _x34 h20
  exact c20003 h h3 h17 h4 h20 h10 h23 h22 _x27 _x34 h1 _x37
theorem c20055 (_x21 : p false 5 6) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : ¬ p false 2 3 := fun t => c20048 h t _x23 _x8 _x14 _x27 _x34 _x39 _x37
  have h5 : p true 2 3 := Classical.byContradiction (fun t => c12 h h4 t)
  have h6 : ¬ p true 0 1 := fun t => c167 h _x27 t h3 _x34 h5 _x39
  have h7 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h6)
  have h8 : ¬ p false 3 4 := fun t => c40 h h2 h7 _x8 t h1 _x14
  have h9 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h10 : ¬ p true 1 2 := fun t => c251 h _x27 h9 h3 t h5 _x39
  have h11 : ¬ p false 3 6 := fun t => c284 h h2 h7 _x8 t _x21 _x14
  have h12 : ¬ p false 0 3 := fun t => c20052 h t h11 _x21 h8 h2 _x8 h1 _x14
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c239 h _x27 h13 h5 _x34 h3 t
  have h15 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h16 : ¬ p false 4 6 := fun t => c424 h h2 h7 h15 t h1 _x14
  have h17 : ¬ p false 2 4 := fun t => c428 h h2 h7 h15 _x21 h1 t
  have h18 : p true 5 6 := Classical.byContradiction (fun t => c20054 h t _x21 _x23 _x8 _x14 _x27 _x34 _x39 _x37)
  have h19 : ¬ p true 2 5 := fun t => c705 h h9 h13 _x39 h18 t _x34
  have h20 : ¬ p true 0 5 := fun t => c709 h t h9 _x34 h5 _x39 h18
  have h21 : ¬ p true 4 5 := fun t => c671 h _x27 h13 h5 _x34 t h18
  have h22 : ¬ p true 3 5 := fun t => c707 h _x27 h9 _x34 h5 t h18
  have h23 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h20)
  have h24 : p true 1 3 := Classical.byContradiction (fun t => c1356 h h6 h10 t h14 h20 h19 h22 h21)
  have h25 : ¬ p false 0 6 := fun t => c18496 h t h4 _x14 h23 _x8 h12 h15 h16 h17 h2 h1
  exact c13066 h h25 h24 _x23 h3 h8 h0 h21
theorem c20056 (_x24 : p true 0 3) (_x35 : ¬ p true 2 5) (_x38 : ¬ p true 3 5) (_x26 : ¬ p true 0 5) (_x42 : p true 5 6) (_x16 : ¬ p false 3 4) (_x28 : ¬ p true 1 2) (_x22 : ¬ p true 0 1) (_x33 : p true 2 3) (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 1 6 := fun t => c239 h _x27 _x24 _x33 _x34 _x30 t
  have h4 : ¬ p true 4 5 := fun t => c671 h _x27 _x24 _x33 _x34 t _x42
  have h5 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c1356 h _x22 _x28 t h3 _x26 _x35 _x38 h4)
  have h7 : ¬ p false 0 6 := fun t => c334 h t h2 _x14 h1 _x8 h5
  exact c13066 h h7 h6 _x23 _x30 _x16 h0 h4
theorem c20057 (_x23 : ¬ p true 0 2) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h3 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h4 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h5 : ¬ p false 2 3 := fun t => c20048 h t _x23 _x8 _x14 _x27 _x34 _x39 _x37
  have h6 : p true 2 3 := Classical.byContradiction (fun t => c12 h h5 t)
  have h7 : ¬ p true 0 1 := fun t => c167 h _x27 t h3 _x34 h6 _x39
  have h8 : ¬ p true 1 2 := fun t => c251 h _x27 h2 h3 t h6 _x39
  have h9 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h10 : ¬ p false 3 4 := fun t => c40 h h4 h9 _x8 t h1 _x14
  have h11 : ¬ p false 5 6 := fun t => c20055 h t _x23 _x8 _x14 _x27 _x34 _x39 _x37
  have h12 : p true 5 6 := Classical.byContradiction (fun t => c21 h h11 t)
  have h13 : ¬ p true 0 5 := fun t => c709 h t h2 _x34 h6 _x39 h12
  have h14 : ¬ p true 3 5 := fun t => c707 h _x27 h2 _x34 h6 t h12
  have h15 : ¬ p true 2 5 := fun t => c715 h _x27 h2 _x37 h6 t h12
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h13)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h14)
  have h18 : ¬ p false 0 4 := fun t => c18992 h t h17 _x8 h1 h4
  have h19 : ¬ p false 2 4 := fun t => c44 h h4 h9 _x8 h17 h1 t
  have h20 : ¬ p true 0 3 := fun t => c20056 h t h15 h14 h13 h12 h10 h8 h7 h6 _x23 _x8 _x14 _x27 _x34 h3
  have h21 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h20)
  have h22 : ¬ p false 1 4 := fun t => c104 h h21 h4 _x14 h1 t _x8
  have h23 : p false 1 6 := Classical.byContradiction (fun t => c18536 h h16 h17 h10 h9 h22 _x14 h21 _x8 t h19 h4)
  have h24 : ¬ p false 3 6 := fun t => c332 h h21 h4 _x14 h0 h23 t
  have h25 : ¬ p false 2 6 := fun t => c352 h h16 h21 _x8 h23 t _x14
  have h26 : ¬ p false 0 6 := fun t => c19017 h t h21 h23 _x14 h17
  exact c17192 h h21 h22 h17 h24 h1 h0 h4 h25 h26 h18 _x8
theorem c20058 (_x33 : p true 2 3) (_x22 : ¬ p true 0 1) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x42 : p true 5 6) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 5 := fun t => c655 h _x25 _x23 t _x42 _x39 _x37
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h1 _x37 _x39
  have h3 : ¬ p true 1 6 := fun t => c209 h _x25 _x23 _x33 _x39 t h1
  have h4 : ¬ p true 4 5 := fun t => c623 h _x27 _x23 _x33 _x37 t _x42
  exact c1356 h _x22 h2 _x29 h3 _x26 h0 _x38 h4
theorem c20059 (_x11 : p false 1 6) (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 6 := fun t => c376 h t _x5 _x14 _x12 _x8 _x11
  have h1 : ¬ p false 3 6 := fun t => c18888 h t _x3 _x14 _x5 _x11
  have h2 : ¬ p false 2 6 := fun t => c298 h _x5 _x1 _x11 t _x12 _x17
  exact c1833 h _x4 _x9 _x13 _x16 h0 h2 h1 _x21
theorem c20060 (_x6 : ¬ p false 0 6) (_x11 : ¬ p false 1 6) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c1835 h _x4 _x9 _x13 _x16 _x6 _x11 t _x21)
  have h2 : p false 3 6 := Classical.byContradiction (fun t => c1834 h _x4 _x9 _x13 _x16 _x6 _x11 t _x21)
  exact c288 h _x3 _x1 h0 _x14 h1 h2
theorem c20061 (_x9 : ¬ p false 1 4) (_x12 : p false 2 3) (_x14 : p false 2 5) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x13 : ¬ p false 2 4) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x5 : p false 0 5) (_x17 : p false 3 5) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) : False := by
  have h0 : ¬ p false 1 6 := fun t => c20059 h t _x9 _x12 _x16 _x1 _x13 _x4 _x3 _x5 _x17 _x21 _x8 _x14
  have h1 : p false 0 6 := Classical.byContradiction (fun t => c20060 h t h0 _x9 _x16 _x1 _x13 _x4 _x3 _x21 _x14)
  have h2 : ¬ p false 2 6 := fun t => c18911 h h1 t _x8 _x5 _x17
  have h3 : ¬ p false 3 6 := fun t => c18915 h t h1 _x14 _x8 _x5
  exact c1832 h _x4 _x9 _x13 _x16 h0 h2 h3 _x21
theorem c20062 (_x22 : ¬ p true 0 1) (_x3 : p false 0 3) (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x21 : ¬ p false 5 6) (_x29 : ¬ p true 1 3) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 0 5 := Classical.byContradiction (fun t => c5 h t _x26)
  have h1 : ¬ p false 2 4 := fun t => c18921 h _x3 t _x8 _x19 h0
  have h2 : ¬ p false 0 4 := fun t => c19010 h _x3 t _x8 _x14 _x19
  have h3 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h4 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h5 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h6 : ¬ p false 3 4 := fun t => c18898 h h5 t _x3 _x14 _x19
  have h7 : ¬ p true 2 3 := fun t => c20058 h t _x22 _x26 _x38 h4 _x29 _x23 _x25 _x27 _x39 _x37
  have h8 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h9 : ¬ p false 1 4 := fun t => c18919 h t h8 _x3 h0 _x19
  exact c20061 h h9 h8 _x14 h6 h5 h1 h2 _x3 h0 h3 _x21 _x8
theorem c20063 (_x3 : p false 0 3) (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c20057 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h1 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h2 : ¬ p true 0 5 := fun t => c637 h t h0 _x34 _x37 _x39 h1
  have h3 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h4 : ¬ p true 3 5 := fun t => c635 h _x27 h0 _x34 _x37 t h1
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p true 1 3 := fun t => c211 h _x27 h0 _x34 h5 t _x39
  have h7 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c20062 h t _x3 h2 h4 _x21 h6 h0 _x8 h7 _x14 h8 _x27 _x39 _x37)
  have h10 : ¬ p true 1 6 := fun t => c185 h h0 h9 t _x39 _x37 _x34
  have h11 : ¬ p true 2 6 := fun t => c173 h h0 h9 h5 _x37 _x39 t
  have h12 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h10)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  exact c352 h h3 _x3 _x8 h12 h13 _x14
theorem c20064 (_x21 : ¬ p false 5 6) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c20057 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h2 : ¬ p true 1 2 := fun t => c195 h _x27 h1 t h0 _x37 _x39
  have h3 : ¬ p true 1 3 := fun t => c211 h _x27 h1 _x34 h0 t _x39
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h _x21 t)
  have h7 : ¬ p true 3 5 := fun t => c635 h _x27 h1 _x34 _x37 t h6
  have h8 : ¬ p true 0 5 := fun t => c637 h t h1 _x34 _x37 _x39 h6
  have h9 : ¬ p true 2 5 := fun t => c655 h h5 h1 t h6 _x39 _x37
  have h10 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h11 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h12 : ¬ p false 0 3 := fun t => c20063 h t _x21 _x8 _x14 _x27 _x34 _x39 _x37
  have h13 : p true 0 3 := Classical.byContradiction (fun t => c3 h h12 t)
  have h14 : ¬ p true 1 6 := fun t => c213 h h13 h1 _x34 h0 t _x39
  have h15 : ¬ p true 4 5 := fun t => c641 h h13 h1 _x34 t h6 _x39
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h14)
  have h17 : p true 0 1 := Classical.byContradiction (fun t => c1356 h t h2 h3 h14 h8 h9 h7 h15)
  have h18 : ¬ p true 2 3 := fun t => c167 h _x27 h17 h0 _x34 t _x39
  have h19 : ¬ p true 2 6 := fun t => c169 h h13 h17 h0 _x34 t _x39
  have h20 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h18)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h22 : ¬ p false 0 6 := fun t => c376 h t h11 _x14 h20 _x8 h16
  have h23 : ¬ p false 4 6 := fun t => c794 h h16 _x8 h20 _x14 h4 t
  have h24 : ¬ p false 0 2 := fun t => c338 h h11 t h21 h16 _x8 h10
  have h25 : ¬ p false 1 4 := fun t => c844 h h16 t h4 h10 h20 h21
  have h26 : ¬ p false 0 1 := fun t => c298 h h11 t h16 h21 h20 h10
  have h27 : ¬ p false 2 4 := fun t => c814 h h16 _x8 h10 h4 t h21
  have h28 : ¬ p false 3 4 := fun t => c806 h h16 _x8 t h4 _x14 h21
  exact c1030 h h26 h24 h12 h22 h25 h27 h28 h23
theorem c20065 (_x22 : p true 0 1) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 3 := fun t => c167 h _x27 _x22 _x30 _x34 t _x39
  have h2 : ¬ p true 2 6 := fun t => c169 h _x24 _x22 _x30 _x34 t _x39
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h5 : ¬ p false 0 2 := fun t => c324 h _x5 t h3 _x8 _x11 _x21
  have h6 : ¬ p false 2 4 := fun t => c790 h _x11 _x8 h3 t _x19 _x21
  have h7 : ¬ p false 3 4 := fun t => c18986 h h3 _x21 _x11 t _x19
  have h8 : ¬ p false 1 4 := fun t => c800 h t _x8 h3 h4 _x21 _x19
  have h9 : ¬ p false 0 1 := fun t => c298 h _x5 t _x11 h4 h3 _x17
  exact c15248 h h3 h7 h8 _x19 h0 h6 h9 h5 h4 _x3 _x8
theorem c20066 (_x38 : ¬ p true 3 5) (_x26 : ¬ p true 0 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p true 1 6 := fun t => c213 h _x24 _x23 _x34 h0 t _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h0 _x37 _x39
  have h4 : ¬ p true 1 3 := fun t => c211 h _x27 _x23 _x34 h0 t _x39
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t _x38)
  have h7 : ¬ p true 0 1 := fun t => c20065 h t h6 _x5 _x3 h2 _x24 _x21 _x8 _x19 _x27 _x34 h0 _x39
  have h8 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h7)
  have h9 : ¬ p true 4 5 := fun t => c19970 h _x23 _x24 _x26 h8 t _x27 _x34 _x39 _x37
  have h10 : p true 5 6 := Classical.byContradiction (fun t => c20053 h h9 h4 _x26 t h1 h3 h7 h5 _x27 _x34 _x39)
  have h11 : p true 2 5 := Classical.byContradiction (fun t => c1356 h h7 h3 h4 h1 _x26 t _x38 h9)
  exact c655 h h5 _x23 h11 h10 _x39 _x37
theorem c20067 (_x22 : p true 0 1) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 3 := fun t => c167 h _x27 _x22 _x30 _x34 t _x39
  have h2 : ¬ p true 2 6 := fun t => c169 h _x24 _x22 _x30 _x34 t _x39
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h5 : ¬ p false 0 2 := fun t => c324 h _x5 t h3 _x8 _x11 _x21
  have h6 : ¬ p false 2 4 := fun t => c790 h _x11 _x8 h3 t _x19 _x21
  have h7 : ¬ p false 3 4 := fun t => c18986 h h3 _x21 _x11 t _x19
  have h8 : ¬ p false 1 4 := fun t => c800 h t _x8 h3 h4 _x21 _x19
  have h9 : ¬ p false 0 1 := fun t => c276 h _x5 t _x8 h3 h4 _x21
  exact c15248 h h3 h7 h8 _x19 h0 h6 h9 h5 h4 _x3 _x8
theorem c20068 (_x26 : ¬ p true 0 5) (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p true 1 6 := fun t => c213 h _x24 _x23 _x34 h0 t _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p true 0 1 := fun t => c20067 h t _x5 _x3 h2 _x24 _x21 _x8 _x19 _x27 _x34 h0 _x39
  have h4 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h3)
  have h5 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h0 _x37 _x39
  have h6 : ¬ p true 1 3 := fun t => c211 h _x27 _x23 _x34 h0 t _x39
  have h7 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c20066 h t _x26 _x5 _x3 _x24 _x21 _x23 _x8 _x19 _x27 _x34 _x39 _x37)
  have h9 : ¬ p true 4 5 := fun t => c19970 h _x23 _x24 _x26 h4 t _x27 _x34 _x39 _x37
  have h10 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 _x37 h8 t
  exact c20053 h h9 h6 _x26 h10 h1 h5 h3 h7 _x27 _x34 _x39
theorem c20069 (_x38 : p true 3 5) (_x26 : p true 0 5) (_x1 : p false 0 1) (_x5 : p false 0 5) (_x23 : p true 0 2) (_x19 : p false 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 4 6 := fun t => c643 h _x26 _x23 _x34 t _x39 _x38
  have h1 : ¬ p true 2 6 := fun t => c737 h _x27 _x26 _x38 _x37 _x34 t
  have h2 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h0)
  have h3 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  exact c18907 h h2 h3 _x5 _x19 _x1
theorem c20070 (_x5 : p false 0 5) (_x3 : ¬ p false 0 3) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p true 1 6 := fun t => c213 h _x24 _x23 _x34 h0 t _x39
  have h2 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h1)
  have h3 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h0 _x37 _x39
  have h4 : ¬ p true 1 3 := fun t => c211 h _x27 _x23 _x34 h0 t _x39
  have h5 : ¬ p true 0 1 := fun t => c20067 h t _x5 _x3 h2 _x24 _x21 _x8 _x19 _x27 _x34 h0 _x39
  have h6 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h5)
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c20068 h t _x5 _x3 _x24 _x21 _x23 _x8 _x19 _x27 _x34 _x39 _x37)
  have h8 : ¬ p true 2 5 := fun t => c733 h _x27 h7 t _x34 _x37 _x39
  have h9 : ¬ p true 5 6 := fun t => c637 h h7 _x23 _x34 _x37 _x39 t
  have h10 : ¬ p true 3 5 := fun t => c20069 h t h7 h6 _x5 _x23 _x19 _x27 _x34 _x39 _x37
  have h11 : p true 4 5 := Classical.byContradiction (fun t => c1352 h h5 h3 h4 h1 h8 h10 t h9)
  have h12 : ¬ p true 2 3 := fun t => c739 h _x27 h7 h11 _x34 t _x39
  have h13 : ¬ p true 2 6 := fun t => c699 h h7 _x24 _x39 t _x34 h11
  have h14 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h12)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  exact c276 h _x5 h6 _x8 h14 h15 _x21
theorem c20071 (_x40 : p true 4 5) (_x1 : p false 0 1) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x23 : p true 0 2) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) : False := by
  have h0 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h1 : ¬ p true 2 3 := fun t => c739 h _x27 h0 _x40 _x34 t _x39
  have h2 : ¬ p true 2 6 := fun t => c699 h h0 _x24 _x39 t _x34 _x40
  have h3 : ¬ p true 3 5 := fun t => c639 h _x27 _x23 _x34 _x40 t _x39
  have h4 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h5 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h7 : ¬ p false 2 4 := fun t => c790 h _x11 _x8 h4 t _x19 _x21
  have h8 : ¬ p false 4 6 := fun t => c794 h _x11 _x8 h4 _x14 _x19 t
  have h9 : ¬ p false 0 2 := fun t => c308 h t _x1 _x11 _x21 h6 h4
  have h10 : ¬ p false 0 6 := fun t => c274 h t _x1 _x8 h4 _x14 _x21
  have h11 : ¬ p false 3 4 := fun t => c18986 h h4 _x21 _x11 t _x19
  have h12 : ¬ p false 1 4 := fun t => c800 h t _x8 h4 h5 _x21 _x19
  exact c1015 h h9 _x3 _x5 h10 h12 h7 h11 h8
theorem c20072 (_x22 : ¬ p true 0 1) (_x3 : ¬ p false 0 3) (_x24 : p true 0 3) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 2 := Classical.byContradiction (fun t => c20057 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h1 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h2 : p false 5 6 := Classical.byContradiction (fun t => c20064 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h3 : ¬ p false 0 5 := fun t => c20070 h t _x3 _x24 h2 h0 _x8 h1 _x27 _x34 _x39 _x37
  have h4 : p true 0 5 := Classical.byContradiction (fun t => c5 h h3 t)
  have h5 : ¬ p true 5 6 := fun t => c637 h h4 h0 _x34 _x37 _x39 t
  have h6 : ¬ p true 2 5 := fun t => c733 h _x27 h4 t _x34 _x37 _x39
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p true 1 6 := fun t => c213 h _x24 h0 _x34 h7 t _x39
  have h9 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h8)
  have h10 : ¬ p true 1 2 := fun t => c195 h _x27 h0 t h7 _x37 _x39
  have h11 : ¬ p true 1 3 := fun t => c211 h _x27 h0 _x34 h7 t _x39
  have h12 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h13 : ¬ p true 4 5 := fun t => c20071 h t h12 h3 _x3 h9 _x24 h2 h0 _x8 h1 _x14 _x27 _x34 _x39
  have h14 : p true 3 5 := Classical.byContradiction (fun t => c1352 h _x22 h10 h11 h8 h6 t h13 h5)
  have h15 : ¬ p true 4 6 := fun t => c643 h h4 h0 _x34 t _x39 h14
  have h16 : ¬ p true 2 6 := fun t => c737 h _x27 h4 h14 _x37 _x34 t
  have h17 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h15)
  have h18 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h16)
  have h19 : ¬ p false 0 4 := fun t => c18903 h h17 h2 h12 t _x14
  have h20 : ¬ p false 2 3 := fun t => c794 h h9 _x8 t _x14 h1 h17
  have h21 : ¬ p false 3 4 := fun t => c18978 h h17 h2 _x8 t _x14
  have h22 : ¬ p false 0 6 := fun t => c18892 h h17 t _x14 h12 h1
  have h23 : ¬ p false 3 6 := fun t => c18956 h h17 t _x8 h1 _x14
  have h24 : ¬ p false 0 2 := fun t => c424 h t h12 h9 h17 h1 _x14
  have h25 : ¬ p false 3 5 := fun t => c19024 h h17 h18 t h1 _x8
  exact c962 h h24 h19 h3 h22 h20 h21 h25 h23
theorem c20073 (_x1 : p false 0 1) (_x17 : p false 3 5) (_x9 : ¬ p false 1 4) (_x16 : ¬ p false 3 4) (_x20 : ¬ p false 4 6) (_x13 : ¬ p false 2 4) (_x12 : p false 2 3) (_x5 : ¬ p false 0 5) (_x3 : ¬ p false 0 3) (_x11 : p false 1 6) (_x21 : p false 5 6) (_x8 : p false 1 3) (_x14 : p false 2 5) : False := by
  have h0 : ¬ p false 0 2 := fun t => c308 h t _x1 _x11 _x21 _x17 _x12
  have h1 : ¬ p false 0 6 := fun t => c274 h t _x1 _x8 _x12 _x14 _x21
  exact c1015 h h0 _x3 _x5 h1 _x9 _x13 _x16 _x20
theorem c20074 (_x3 : ¬ p false 0 3) (_x24 : p true 0 3) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 2 := Classical.byContradiction (fun t => c20057 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : ¬ p true 1 6 := fun t => c213 h _x24 h1 _x34 h2 t _x39
  have h4 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h3)
  have h5 : p false 5 6 := Classical.byContradiction (fun t => c20064 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h6 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h7 : ¬ p false 0 5 := fun t => c20070 h t _x3 _x24 h5 h1 _x8 h6 _x27 _x34 _x39 _x37
  have h8 : p true 0 5 := Classical.byContradiction (fun t => c5 h h7 t)
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c20072 h t _x3 _x24 _x8 _x14 _x27 _x34 _x39 _x37)
  have h10 : ¬ p true 2 3 := fun t => c167 h _x27 h9 h2 _x34 t _x39
  have h11 : ¬ p true 2 6 := fun t => c169 h _x24 h9 h2 _x34 t _x39
  have h12 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h10)
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h11)
  have h14 : ¬ p false 2 4 := fun t => c790 h h4 _x8 h12 t h6 h5
  have h15 : ¬ p false 4 6 := fun t => c794 h h4 _x8 h12 _x14 h6 t
  have h16 : ¬ p false 3 4 := fun t => c18986 h h12 h5 h4 t h6
  have h17 : ¬ p false 1 4 := fun t => c800 h t _x8 h12 h13 h5 h6
  have h18 : p true 4 6 := Classical.byContradiction (fun t => c20 h h15 t)
  have h19 : ¬ p true 3 5 := fun t => c643 h h8 h1 _x34 h18 _x39 t
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h19)
  have h21 : ¬ p false 0 1 := fun t => c20073 h t h20 h17 h16 h15 h14 h12 h7 _x3 h4 h5 _x8 _x14
  have h22 : p false 0 2 := Classical.byContradiction (fun t => c15248 h h12 h16 h17 h6 h0 h14 h21 t h13 _x3 _x8)
  have h23 : p false 0 6 := Classical.byContradiction (fun t => c1020 h h21 _x3 h7 t h17 h14 h16 h15)
  exact c334 h h23 h22 _x14 h20 _x8 h4
theorem c20075 (_x1 : ¬ p false 0 1) (_x5 : ¬ p false 0 5) (_x6 : ¬ p false 0 6) (_x2 : ¬ p false 0 2) (_x11 : p false 1 6) (_x24 : p true 0 3) (_x21 : p false 5 6) (_x8 : p false 1 3) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) (_x39 : p true 3 6) : False := by
  have h0 : p true 0 1 := Classical.byContradiction (fun t => c1 h _x1 t)
  have h1 : ¬ p true 2 3 := fun t => c167 h _x27 h0 _x30 _x34 t _x39
  have h2 : ¬ p true 2 6 := fun t => c169 h _x24 h0 _x30 _x34 t _x39
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h4 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h2)
  have h5 : ¬ p false 2 4 := fun t => c790 h _x11 _x8 h3 t _x19 _x21
  have h6 : ¬ p false 4 6 := fun t => c794 h _x11 _x8 h3 _x14 _x19 t
  have h7 : ¬ p false 3 4 := fun t => c18986 h h3 _x21 _x11 t _x19
  have h8 : ¬ p false 1 4 := fun t => c800 h t _x8 h3 h4 _x21 _x19
  exact c1025 h _x1 _x2 _x5 _x6 h8 h5 h7 h6
theorem c20076 (_x5 : ¬ p false 0 5) (_x24 : p true 0 3) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c20064 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h1 : p false 0 3 := Classical.byContradiction (fun t => c20074 h t _x24 _x8 _x14 _x27 _x34 _x39 _x37)
  have h2 : ¬ p false 0 6 := fun t => c18974 h h0 t _x14 _x8 h1
  have h3 : p true 0 2 := Classical.byContradiction (fun t => c20057 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p true 1 6 := fun t => c213 h _x24 h3 _x34 h4 t _x39
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h5)
  have h7 : ¬ p false 0 2 := fun t => c336 h h1 t _x14 h0 h6 _x8
  have h8 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h9 : ¬ p false 0 4 := fun t => c19010 h h1 t _x8 _x14 h8
  have h10 : ¬ p true 1 2 := fun t => c195 h _x27 h3 t h4 _x37 _x39
  have h11 : ¬ p true 1 3 := fun t => c211 h _x27 h3 _x34 h4 t _x39
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h13 : p true 0 5 := Classical.byContradiction (fun t => c5 h _x5 t)
  have h14 : ¬ p true 2 5 := fun t => c733 h _x27 h13 t _x34 _x37 _x39
  have h15 : ¬ p true 5 6 := fun t => c637 h h13 h3 _x34 _x37 _x39 t
  have h16 : p false 0 1 := Classical.byContradiction (fun t => c20075 h t _x5 h2 h7 h6 _x24 h0 _x8 h8 _x14 _x27 _x34 h4 _x39)
  have h17 : ¬ p false 3 4 := fun t => c18898 h h16 t h1 _x14 h8
  have h18 : ¬ p false 3 6 := fun t => c18984 h t h0 _x14 h1 h16
  have h19 : ¬ p false 2 3 := fun t => c306 h h1 h16 h6 h0 _x14 t
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c962 h h7 h9 _x5 h2 h19 h17 t h18)
  have h21 : p true 2 3 := Classical.byContradiction (fun t => c12 h h19 t)
  have h22 : ¬ p false 2 6 := fun t => c18985 h h0 h1 h16 t h20
  have h23 : ¬ p true 0 1 := fun t => c167 h _x27 t h4 _x34 h21 _x39
  have h24 : ¬ p true 4 5 := fun t => c739 h _x27 h13 t _x34 h21 _x39
  have h25 : p true 2 6 := Classical.byContradiction (fun t => c15 h h22 t)
  have h26 : p true 3 5 := Classical.byContradiction (fun t => c1352 h h23 h10 h11 h5 h14 t h24 h15)
  exact c713 h h13 h12 _x34 h25 _x39 h26
theorem c20077 (_x38 : p true 3 5) (_x40 : ¬ p true 4 5) (_x22 : ¬ p true 0 1) (_x41 : p true 4 6) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h0 _x37 _x39
  have h2 : ¬ p true 1 3 := fun t => c211 h _x27 _x23 _x34 h0 t _x39
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h4 : ¬ p true 5 6 := fun t => c635 h _x27 _x23 _x34 _x37 _x38 t
  have h5 : ¬ p true 0 5 := fun t => c643 h t _x23 _x34 _x41 _x39 _x38
  exact c20053 h _x40 h2 h5 h4 _x32 h1 _x22 h3 _x27 _x34 _x39
theorem c20078 (_x26 : ¬ p true 0 5) (_x38 : ¬ p true 3 5) (_x40 : ¬ p true 4 5) (_x33 : p true 2 3) (_x32 : ¬ p true 1 6) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p true 0 1 := fun t => c167 h _x27 t h0 _x34 _x33 _x39
  have h2 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h0 _x37 _x39
  have h3 : ¬ p true 1 3 := fun t => c211 h _x27 _x23 _x34 h0 t _x39
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h5 : ¬ p true 5 6 := fun t => c20058 h _x33 h1 _x26 _x38 t h3 _x23 h4 _x27 _x39 _x37
  exact c20053 h _x40 h3 _x26 h5 _x32 h2 h1 h4 _x27 _x34 _x39
theorem c20079 (_x24 : p true 0 3) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c20064 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c20057 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h3 : ¬ p true 1 2 := fun t => c195 h _x27 h2 t h1 _x37 _x39
  have h4 : ¬ p true 1 3 := fun t => c211 h _x27 h2 _x34 h1 t _x39
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h6 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h7 : ¬ p true 1 6 := fun t => c213 h _x24 h2 _x34 h1 t _x39
  have h8 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h7)
  have h9 : p false 0 3 := Classical.byContradiction (fun t => c20074 h t _x24 _x8 _x14 _x27 _x34 _x39 _x37)
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c20076 h t _x24 _x8 _x14 _x27 _x34 _x39 _x37)
  have h11 : ¬ p false 2 3 := fun t => c18920 h h0 h9 h8 t h10
  have h12 : ¬ p false 2 6 := fun t => c18940 h h9 h0 t _x8 h10
  have h13 : ¬ p false 4 6 := fun t => c558 h h10 h9 _x8 h8 t h5
  have h14 : p true 2 3 := Classical.byContradiction (fun t => c12 h h11 t)
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c15 h h12 t)
  have h16 : p true 4 6 := Classical.byContradiction (fun t => c20 h h13 t)
  have h17 : ¬ p true 0 1 := fun t => c167 h _x27 t h1 _x34 h14 _x39
  have h18 : ¬ p true 4 5 := fun t => c18256 h _x24 h17 h16 h4 _x39 h7 h2 h6 _x34 h15 t
  have h19 : ¬ p true 3 5 := fun t => c20077 h t h18 h17 h16 h7 h2 _x27 _x34 _x39 _x37
  have h20 : p true 0 5 := Classical.byContradiction (fun t => c20078 h t h19 h18 h14 h7 h2 _x27 _x34 _x39 _x37)
  have h21 : ¬ p true 2 5 := fun t => c733 h _x27 h20 t _x34 _x37 _x39
  have h22 : ¬ p true 5 6 := fun t => c637 h h20 h2 _x34 _x37 _x39 t
  exact c1352 h h17 h3 h4 h7 h21 h19 h18 h22
theorem c20080 (_x38 : ¬ p true 3 5) (_x33 : p true 2 3) (_x23 : p true 0 2) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : ¬ p true 0 1 := fun t => c167 h _x27 t h0 _x34 _x33 _x39
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h3 : ¬ p true 1 6 := fun t => c209 h h2 _x23 _x33 _x39 t h0
  have h4 : ¬ p true 1 2 := fun t => c195 h _x27 _x23 t h0 _x37 _x39
  have h5 : ¬ p true 1 3 := fun t => c211 h _x27 _x23 _x34 h0 t _x39
  have h6 : ¬ p true 4 5 := fun t => c20018 h _x33 _x23 _x38 t _x27 _x34 _x39 _x37
  have h7 : p true 0 5 := Classical.byContradiction (fun t => c20078 h t _x38 h6 _x33 h3 _x23 _x27 _x34 _x39 _x37)
  have h8 : ¬ p true 2 5 := fun t => c733 h _x27 h7 t _x34 _x37 _x39
  have h9 : ¬ p true 5 6 := fun t => c637 h h7 _x23 _x34 _x37 _x39 t
  exact c1352 h h1 h4 h5 h3 h8 _x38 h6 h9
theorem c20081 (_x33 : p true 2 3) (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 5 6 := Classical.byContradiction (fun t => c20064 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h1 : ¬ p true 0 3 := fun t => c20079 h t _x8 _x14 _x27 _x34 _x39 _x37
  have h2 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h1)
  have h3 : ¬ p false 0 6 := fun t => c18974 h h0 t _x14 _x8 h2
  have h4 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h5 : ¬ p false 0 4 := fun t => c19010 h h2 t _x8 _x14 h4
  have h6 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h7 : p true 0 2 := Classical.byContradiction (fun t => c20057 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h8 : ¬ p true 1 2 := fun t => c195 h _x27 h7 t h6 _x37 _x39
  have h9 : ¬ p true 1 3 := fun t => c211 h _x27 h7 _x34 h6 t _x39
  have h10 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h11 : ¬ p true 1 6 := fun t => c209 h h10 h7 _x33 _x39 t h6
  have h12 : ¬ p true 0 1 := fun t => c167 h _x27 t h6 _x34 _x33 _x39
  have h13 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h11)
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h15 : ¬ p false 3 4 := fun t => c18898 h h14 t h2 _x14 h4
  have h16 : ¬ p false 3 6 := fun t => c18984 h t h0 _x14 h2 h14
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c20080 h t _x33 h7 _x27 _x34 _x39 _x37)
  have h18 : ¬ p true 4 5 := fun t => c639 h _x27 h7 _x34 t h17 _x39
  have h19 : ¬ p true 5 6 := fun t => c635 h _x27 h7 _x34 _x37 h17 t
  have h20 : ¬ p true 4 6 := fun t => c20077 h h17 h18 h12 t h11 h7 _x27 _x34 _x39 _x37
  have h21 : p true 0 5 := Classical.byContradiction (fun t => c20053 h h18 h9 t h19 h11 h8 h12 h10 _x27 _x34 _x39)
  have h22 : p false 4 6 := Classical.byContradiction (fun t => c20 h t h20)
  have h23 : ¬ p false 0 5 := fun t => c20069 h h17 h21 h14 t h7 h4 _x27 _x34 _x39 _x37
  have h24 : ¬ p false 3 5 := fun t => c544 h h2 h14 h13 h22 h4 t
  exact c13305 h h23 h5 h16 h15 h13 h4 _x14 h22 h3 h24
theorem c20082 (_x1 : p false 0 1) (_x12 : p false 2 3) (_x6 : ¬ p false 0 6) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 4 := fun t => c18898 h _x1 t _x3 _x14 _x19
  have h2 : ¬ p false 3 6 := fun t => c18984 h t _x21 _x14 _x3 _x1
  have h3 : ¬ p false 1 6 := fun t => c306 h _x3 _x1 t _x21 _x14 _x12
  have h4 : ¬ p false 2 6 := fun t => c294 h _x3 _x1 h0 _x21 t _x12
  have h5 : ¬ p false 1 4 := fun t => c54 h _x3 _x1 t _x19 _x14 _x12
  have h6 : ¬ p false 2 4 := fun t => c66 h _x3 _x1 h0 _x19 t _x12
  exact c1836 h _x4 h5 h6 h1 _x6 h3 h4 h2
theorem c20083 (_x8 : p false 1 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : p true 0 2 := Classical.byContradiction (fun t => c20057 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h3 : p false 5 6 := Classical.byContradiction (fun t => c20064 h t _x8 _x14 _x27 _x34 _x39 _x37)
  have h4 : ¬ p true 0 3 := fun t => c20079 h t _x8 _x14 _x27 _x34 _x39 _x37
  have h5 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h4)
  have h6 : ¬ p false 0 4 := fun t => c19010 h h5 t _x8 _x14 h0
  have h7 : ¬ p false 0 6 := fun t => c18974 h h3 t _x14 _x8 h5
  have h8 : ¬ p true 2 3 := fun t => c20081 h t _x8 _x14 _x27 _x34 _x39 _x37
  have h9 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h8)
  have h10 : ¬ p false 0 1 := fun t => c20082 h t h9 h7 h6 h5 h3 h0 _x14
  have h11 : p true 0 1 := Classical.byContradiction (fun t => c1 h h10 t)
  have h12 : ¬ p true 1 6 := fun t => c185 h h2 h11 t _x39 _x37 _x34
  have h13 : ¬ p true 2 6 := fun t => c173 h h2 h11 h1 _x37 _x39 t
  have h14 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h12)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h13)
  have h16 : ¬ p false 0 2 := fun t => c336 h h5 t _x14 h3 h14 _x8
  have h17 : ¬ p false 0 5 := fun t => c18920 h h3 h5 h14 h9 t
  have h18 : ¬ p false 2 4 := fun t => c790 h h14 _x8 h9 t h0 h3
  have h19 : ¬ p false 4 6 := fun t => c794 h h14 _x8 h9 _x14 h0 t
  have h20 : ¬ p false 3 4 := fun t => c18986 h h9 h3 h14 t h0
  have h21 : ¬ p false 1 4 := fun t => c800 h t _x8 h9 h15 h3 h0
  exact c1025 h h10 h16 h17 h7 h21 h18 h20 h19
theorem c20084 (_x22 : p true 0 1) (_x33 : ¬ p true 2 3) (_x29 : p true 1 3) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 h1 _x29 _x39
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h4 : ¬ p true 1 2 := fun t => c255 h _x27 h3 _x34 t _x29 _x39
  have h5 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h6 : ¬ p true 4 5 := fun t => c19978 h _x22 _x29 t _x27 _x34 _x39 _x37
  have h7 : ¬ p true 2 6 := fun t => c159 h _x27 _x22 _x29 _x37 _x34 t
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c1556 h h2 h4 _x33 h7 h5 h0 t h6)
  have h9 : p true 5 6 := Classical.byContradiction (fun t => c1554 h h2 h4 _x33 h7 h5 h0 h6 t)
  exact c515 h _x27 _x22 h1 _x37 h8 h9
theorem c20085 (_x36 : ¬ p true 2 6) (_x1 : p false 0 1) (_x33 : ¬ p true 2 3) (_x23 : ¬ p true 0 2) (_x28 : ¬ p true 1 2) (_x29 : p true 1 3) (_x19 : p false 4 5) (_x14 : p false 2 5) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x30 : p true 1 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h3 : ¬ p true 0 5 := fun t => c10284 h t _x29
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h3)
  have h5 : ¬ p false 3 4 := fun t => c18939 h h2 t h4 _x19 _x1
  have h6 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c15 h t _x36)
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c9100 h t _x1 _x14 h7 h1 _x19 _x29)
  have h9 : ¬ p false 3 6 := fun t => c18908 h t h7 h8 h4 _x1
  have h10 : ¬ p false 1 6 := fun t => c298 h h4 _x1 t h7 h2 h8
  have h11 : ¬ p false 0 4 := fun t => c18899 h h2 t _x1 h8 _x19
  have h12 : ¬ p false 1 4 := fun t => c56 h h6 _x1 t _x19 h8 h2
  have h13 : ¬ p false 0 6 := fun t => c290 h t _x1 h1 h8 h2 h7
  have h14 : p true 1 6 := Classical.byContradiction (fun t => c11 h h10 t)
  have h15 : p true 4 5 := Classical.byContradiction (fun t => c13066 h h13 _x29 _x23 _x30 h5 h0 t)
  have h16 : ¬ p true 3 5 := fun t => c605 h _x27 _x25 h15 t _x29 h14
  have h17 : p true 5 6 := Classical.byContradiction (fun t => c1555 h _x23 _x28 _x33 _x36 h3 h0 h16 t)
  have h18 : ¬ p true 0 3 := fun t => c551 h _x27 t _x29 _x30 h15 h17
  have h19 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h20 : ¬ p false 2 4 := fun t => c66 h h19 _x1 h1 _x19 t h2
  have h21 : ¬ p false 5 6 := fun t => c294 h h19 _x1 h1 t h7 h2
  exact c1834 h h11 h12 h20 h5 h13 h10 h9 h21
theorem c20086 (_x21 : ¬ p false 5 6) (_x17 : p false 3 5) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x3 : p false 0 3) (_x16 : ¬ p false 3 4) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x2 : p false 0 2) (_x5 : p false 0 5) (_x14 : p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 2 6 := Classical.byContradiction (fun t => c20030 h _x21 t _x13 _x3 _x17 _x9 _x16 _x5 _x4 _x12 _x2 _x14)
  have h2 : ¬ p false 3 6 := fun t => c18908 h t h1 _x17 _x5 _x1
  have h3 : ¬ p false 0 6 := fun t => c19016 h h0 t _x17 _x3 h1
  have h4 : ¬ p false 1 6 := fun t => c360 h _x5 _x3 _x12 h1 t h0
  exact c1834 h _x4 _x9 _x13 _x16 h3 h4 h2 _x21
theorem c20087 (_x33 : ¬ p true 2 3) (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p false 1 3 := fun t => c20083 h t _x14 _x27 _x34 _x39 _x37
  have h3 : p true 1 3 := Classical.byContradiction (fun t => c8 h h2 t)
  have h4 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 h1 h3 _x39
  have h5 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h4)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h3
  have h7 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h8 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h9 : ¬ p true 1 2 := fun t => c255 h _x27 h8 _x34 t h3 _x39
  have h10 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t _x33)
  have h12 : ¬ p true 0 1 := fun t => c20084 h t _x33 h3 _x27 _x34 _x39 _x37
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h12)
  have h14 : ¬ p false 3 4 := fun t => c18939 h h11 t h7 h10 h13
  have h15 : p true 2 6 := Classical.byContradiction (fun t => c20085 h t h13 _x33 h4 h9 h3 h10 _x14 h8 _x27 h1)
  have h16 : p false 0 3 := Classical.byContradiction (fun t => c18613 h t h1 h15 h3 _x34)
  have h17 : ¬ p false 0 4 := fun t => c19012 h h0 h16 h11 t h10
  have h18 : ¬ p false 1 4 := fun t => c18919 h t h11 h16 h7 h10
  have h19 : ¬ p false 2 4 := fun t => c66 h h16 h13 h0 h10 t h11
  have h20 : p false 3 5 := Classical.byContradiction (fun t => c13058 h h18 h19 h3 t)
  have h21 : p false 5 6 := Classical.byContradiction (fun t => c20086 h t h20 h19 h18 h17 h16 h14 h13 h11 h5 h7 _x14)
  have h22 : ¬ p false 0 6 := fun t => c18975 h t h21 h11 h20 h13
  exact c20082 h h13 h11 h22 h17 h16 h21 h10 _x14
theorem c20088 (_x14 : p false 2 5) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h2 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h3 : p false 4 5 := Classical.byContradiction (fun t => c20029 h t _x14 _x27 _x34 _x39 _x37)
  have h4 : ¬ p false 1 3 := fun t => c20083 h t _x14 _x27 _x34 _x39 _x37
  have h5 : p true 1 3 := Classical.byContradiction (fun t => c8 h h4 t)
  have h6 : ¬ p true 0 5 := fun t => c10284 h t h5
  have h7 : ¬ p true 0 2 := fun t => c211 h _x27 t _x34 h2 h5 _x39
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h6)
  have h9 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h7)
  have h10 : p true 2 3 := Classical.byContradiction (fun t => c20087 h t _x14 _x27 _x34 _x39 _x37)
  have h11 : ¬ p true 0 1 := fun t => c167 h _x27 t h2 _x34 h10 _x39
  have h12 : ¬ p true 2 6 := fun t => c253 h _x27 h1 h2 h5 h10 t
  have h13 : ¬ p true 1 6 := fun t => c257 h _x27 h1 _x34 h10 h5 t
  have h14 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h11)
  have h15 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h16 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h13)
  have h17 : p false 3 5 := Classical.byContradiction (fun t => c9100 h t h14 _x14 h15 h0 h3 h5)
  have h18 : ¬ p false 4 6 := fun t => c412 h h9 h14 h0 h3 t h15
  have h19 : ¬ p false 3 6 := fun t => c18908 h t h15 h17 h8 h14
  have h20 : ¬ p false 1 4 := fun t => c458 h h8 h9 h15 h16 t h3
  have h21 : ¬ p false 2 3 := fun t => c298 h h8 h14 h16 h15 t h17
  have h22 : ¬ p false 2 4 := fun t => c418 h h8 h14 h16 h15 t h3
  have h23 : ¬ p false 0 4 := fun t => c460 h t h9 h15 h16 h0 h3
  have h24 : ¬ p false 0 3 := fun t => c300 h t h14 h16 h15 _x14 h17
  exact c1630 h h24 h4 h21 h19 h23 h20 h22 h18
theorem c20089 (_x15 : p false 2 6) (_x21 : p false 5 6) (_x19 : p false 4 5) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x33 : p true 2 3) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x25 : p true 0 4) (_x27 : p true 0 6) (_x34 : p true 2 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c412 h _x2 _x1 h0 _x19 t _x15
  have h2 : ¬ p false 3 6 := fun t => c18908 h t _x15 _x17 _x5 _x1
  have h3 : ¬ p false 1 3 := fun t => c280 h _x2 _x1 t _x17 _x21 _x15
  have h4 : ¬ p false 0 3 := fun t => c18985 h _x21 t _x1 _x15 _x17
  have h5 : ¬ p false 0 4 := fun t => c18973 h _x21 _x15 _x19 t _x1
  have h6 : p true 1 3 := Classical.byContradiction (fun t => c8 h h3 t)
  have h7 : ¬ p false 1 6 := fun t => c6750 h _x5 h4 t h5 h2 h1 _x15 _x1 _x2 _x19 _x17
  have h8 : ¬ p true 1 6 := fun t => c257 h _x27 _x25 _x34 _x33 h6 t
  exact c11 h h7 h8
theorem c20090 (_x33 : p true 2 3) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h1 : ¬ p false 2 5 := fun t => c20088 h t _x27 _x34 _x39 _x37
  have h2 : p true 2 5 := Classical.byContradiction (fun t => c14 h h1 t)
  have h3 : ¬ p true 3 5 := fun t => c711 h _x27 h0 _x34 h2 t _x39
  have h4 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h3)
  have h5 : ¬ p true 0 5 := fun t => c733 h _x27 t h2 _x34 _x37 _x39
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h5)
  have h7 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h8 : ¬ p true 0 1 := fun t => c167 h _x27 t h7 _x34 _x33 _x39
  have h9 : ¬ p true 1 2 := fun t => c251 h _x27 h0 h7 t _x33 _x39
  have h10 : ¬ p true 0 2 := fun t => c20080 h h3 _x33 t _x27 _x34 _x39 _x37
  have h11 : ¬ p true 4 5 := fun t => c723 h _x27 h0 t h2 _x33 _x39
  have h12 : ¬ p true 5 6 := fun t => c715 h _x27 h0 _x37 _x33 h2 t
  have h13 : p false 0 1 := Classical.byContradiction (fun t => c1 h t h8)
  have h14 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h10)
  have h15 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h11)
  have h16 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h17 : ¬ p false 2 6 := fun t => c20089 h t h16 h15 h14 h13 _x33 h4 h6 h0 _x27 _x34
  have h18 : p true 2 6 := Classical.byContradiction (fun t => c15 h h17 t)
  have h19 : ¬ p true 1 3 := fun t => c253 h _x27 h0 h7 t _x33 h18
  have h20 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h19)
  have h21 : p true 1 6 := Classical.byContradiction (fun t => c20053 h h11 h19 h5 h12 t h9 h8 h0 _x27 _x34 _x39)
  have h22 : ¬ p false 2 4 := fun t => c44 h h14 h13 h20 h4 h15 t
  have h23 : ¬ p false 3 4 := fun t => c18933 h h6 t h14 h20 h15
  have h24 : ¬ p false 3 6 := fun t => c18917 h h6 t h14 h20 h16
  have h25 : ¬ p true 0 3 := fun t => c239 h _x27 t _x33 _x34 h7 h21
  have h26 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h25)
  have h27 : p false 4 6 := Classical.byContradiction (fun t => c5002 h h24 t h1 h17 h26 h14 h13)
  exact c18573 h h20 h6 h4 h13 h26 h23 h27 h22 h14 h15
theorem c20091 (_x18 : p false 3 6) (_x3 : p false 0 3) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x5 : p false 0 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 _x8 _x17 _x19 t
  have h2 : ¬ p false 1 4 := fun t => c56 h _x2 _x1 t _x19 _x17 _x12
  have h3 : ¬ p false 0 4 := fun t => c18899 h _x12 t _x1 _x17 _x19
  have h4 : ¬ p false 3 4 := fun t => c18939 h _x12 t _x5 _x19 _x1
  have h5 : ¬ p false 1 6 := fun t => c328 h _x5 _x2 _x12 _x18 t h0
  have h6 : ¬ p false 0 6 := fun t => c18918 h h0 t _x5 _x18 _x12
  exact c18523 h _x5 h4 _x1 h2 _x3 h3 _x8 h6 _x17 h5 h1 _x2
theorem c20092 (_x3 : p false 0 3) (_x19 : p false 4 5) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 2 4 := fun t => c44 h _x2 _x1 _x8 _x17 _x19 t
  have h2 : ¬ p false 1 4 := fun t => c56 h _x2 _x1 t _x19 _x17 _x12
  have h3 : ¬ p false 0 4 := fun t => c18899 h _x12 t _x1 _x17 _x19
  have h4 : ¬ p false 3 4 := fun t => c18939 h _x12 t _x5 _x19 _x1
  have h5 : ¬ p false 4 6 := fun t => c18573 h _x8 _x5 _x17 _x1 _x3 h4 t h1 _x2 _x19
  have h6 : ¬ p false 3 6 := fun t => c20091 h t _x3 _x19 _x8 _x2 _x1 _x12 _x17 _x5
  have h7 : p false 2 6 := Classical.byContradiction (fun t => c5002 h h6 h5 _x14 t _x3 _x2 _x1)
  have h8 : ¬ p false 5 6 := fun t => c280 h _x2 _x1 _x8 _x17 t h7
  have h9 : ¬ p false 1 6 := fun t => c298 h _x5 _x1 t h7 _x12 _x17
  have h10 : ¬ p false 0 6 := fun t => c290 h t _x1 h0 _x17 _x12 h7
  exact c1834 h h3 h2 h1 h4 h10 h9 h6 h8
theorem c20093 (_x19 : p false 4 5) (_x8 : p false 1 3) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 2 3 := fun t => c20090 h t _x27 _x34 _x39 _x37
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h5 : ¬ p false 2 5 := fun t => c20088 h t _x27 _x34 _x39 _x37
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c711 h _x27 h4 _x34 h6 t _x39
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 0 5 := fun t => c733 h _x27 t h6 _x34 _x37 _x39
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 0 4 := fun t => c18899 h h3 t _x1 h8 _x19
  have h12 : ¬ p false 2 4 := fun t => c44 h h1 _x1 _x8 h8 _x19 t
  have h13 : ¬ p false 0 3 := fun t => c20092 h t _x19 _x8 h1 _x1 h3 h8 h10 h5
  have h14 : p true 0 3 := Classical.byContradiction (fun t => c3 h h13 t)
  have h15 : ¬ p true 5 6 := fun t => c705 h h4 h14 _x39 t h6 _x34
  have h16 : ¬ p false 2 6 := fun t => c20035 h t h14 h8 h9 h3 _x23 _x8 _x19 _x27 _x34 _x39 _x37
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h15)
  exact c15167 h h3 h0 h8 h10 h16 h11 h1 h17 _x1 _x19 h12 _x8
theorem c20094 (_x21 : p false 5 6) (_x13 : ¬ p false 2 4) (_x15 : ¬ p false 2 6) (_x9 : ¬ p false 1 4) (_x4 : ¬ p false 0 4) (_x19 : ¬ p false 4 5) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x5 : p false 0 5) : False := by
  have h0 : ¬ p false 3 6 := fun t => c18897 h t _x21 _x1 _x12 _x5
  have h1 : ¬ p false 1 6 := fun t => c308 h _x2 _x1 t _x21 _x17 _x12
  have h2 : ¬ p false 0 6 := fun t => c18975 h t _x21 _x12 _x17 _x1
  exact c1831 h _x4 _x9 _x13 _x19 h2 h1 _x15 h0
theorem c20095 (_x18 : ¬ p false 3 6) (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : ¬ p false 2 6 := fun t => c20028 h t _x3 _x5 _x2 _x17 _x12 _x8 h1 _x19
  have h3 : ¬ p false 5 6 := fun t => c20094 h t _x13 h2 _x9 h1 _x19 _x2 _x1 _x12 _x17 _x5
  have h4 : p false 3 4 := Classical.byContradiction (fun t => c15065 h h2 _x12 _x18 t _x9 h0 h1 _x19 _x1 _x2 _x17 h3 _x8)
  have h5 : p false 4 6 := Classical.byContradiction (fun t => c5002 h _x18 t _x14 h2 _x3 _x2 _x1)
  have h6 : p false 1 6 := Classical.byContradiction (fun t => c20005 h _x13 _x18 t h3 _x5 h2 _x2 _x17 h1 _x19)
  exact c542 h _x5 _x1 h6 h5 h4 _x17
theorem c20096 (_x13 : ¬ p false 2 4) (_x9 : ¬ p false 1 4) (_x3 : p false 0 3) (_x19 : ¬ p false 4 5) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x1 : p false 0 1) (_x12 : p false 2 3) (_x17 : p false 3 5) (_x5 : p false 0 5) (_x14 : ¬ p false 2 5) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 0 4 := fun t => c18026 h t _x3 _x2 _x8
  have h2 : ¬ p false 2 6 := fun t => c20028 h t _x3 _x5 _x2 _x17 _x12 _x8 h1 _x19
  have h3 : ¬ p false 5 6 := fun t => c20094 h t _x13 h2 _x9 h1 _x19 _x2 _x1 _x12 _x17 _x5
  have h4 : p false 3 6 := Classical.byContradiction (fun t => c20095 h t _x13 _x9 _x3 _x19 _x8 _x2 _x1 _x12 _x17 _x5 _x14)
  have h5 : ¬ p false 1 6 := fun t => c328 h _x5 _x2 _x12 h4 t h0
  have h6 : ¬ p false 0 6 := fun t => c18918 h h0 t _x5 h4 _x12
  exact c1830 h h1 _x9 _x13 _x19 h6 h5 h2 h3
theorem c20097 (_x8 : p false 1 3) (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 2 3 := fun t => c20090 h t _x27 _x34 _x39 _x37
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h5 : ¬ p false 2 5 := fun t => c20088 h t _x27 _x34 _x39 _x37
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c711 h _x27 h4 _x34 h6 t _x39
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 0 5 := fun t => c733 h _x27 t h6 _x34 _x37 _x39
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : ¬ p false 4 5 := fun t => c20093 h t _x8 _x23 _x1 _x27 _x34 _x39 _x37
  have h12 : p true 4 5 := Classical.byContradiction (fun t => c19 h h11 t)
  have h13 : ¬ p true 0 3 := fun t => c701 h h4 t _x39 _x36 h6 h12
  have h14 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h13)
  have h15 : ¬ p false 0 4 := fun t => c18026 h t h14 h1 _x8
  have h16 : ¬ p false 1 4 := fun t => c19612 h h1 _x27 _x8 h14 _x1 _x34 _x36 t _x39 _x37
  have h17 : ¬ p false 2 6 := fun t => c20028 h t h14 h10 h1 h8 h3 _x8 h15 h11
  have h18 : p false 2 4 := Classical.byContradiction (fun t => c20096 h t h16 h14 h11 _x8 h1 _x1 h3 h8 h10 h5)
  have h19 : ¬ p false 3 4 := fun t => c18931 h t _x1 h8 h18 h10
  have h20 : ¬ p false 4 6 := fun t => c2437 h h1 _x1 t _x8 h18 h3 h5 h17
  have h21 : p false 3 6 := Classical.byContradiction (fun t => c5002 h t h20 h5 h17 h14 h1 _x1)
  have h22 : ¬ p false 1 6 := fun t => c328 h h10 h1 h3 h21 t h0
  have h23 : ¬ p false 5 6 := fun t => c18917 h h10 h21 h1 _x8 t
  have h24 : ¬ p false 0 6 := fun t => c18918 h h0 t h10 h21 h3
  exact c1825 h h15 h16 h19 h11 h24 h22 h17 h23
theorem c20098 (_x36 : p true 2 6) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 2 3 := fun t => c20090 h t _x27 _x34 _x39 _x37
  have h3 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h2)
  have h4 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h5 : ¬ p false 2 5 := fun t => c20088 h t _x27 _x34 _x39 _x37
  have h6 : p true 2 5 := Classical.byContradiction (fun t => c14 h h5 t)
  have h7 : ¬ p true 3 5 := fun t => c711 h _x27 h4 _x34 h6 t _x39
  have h8 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h7)
  have h9 : ¬ p true 0 5 := fun t => c733 h _x27 t h6 _x34 _x37 _x39
  have h10 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h9)
  have h11 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h12 : ¬ p false 1 3 := fun t => c20097 h t _x36 _x23 _x1 _x27 _x34 _x39 _x37
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h12 t)
  have h14 : ¬ p true 5 6 := fun t => c825 h h11 h13 _x39 t h6 _x34
  have h15 : p false 0 3 := Classical.byContradiction (fun t => c18613 h t h11 _x36 h13 _x34)
  have h16 : ¬ p true 4 5 := fun t => c821 h h11 h13 _x39 _x36 h6 t
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : ¬ p false 0 4 := fun t => c4881 h t h15 _x1 h1
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h16)
  have h20 : ¬ p false 3 6 := fun t => c18897 h t h17 _x1 h3 h10
  have h21 : ¬ p false 1 6 := fun t => c308 h h1 _x1 t h17 h8 h3
  have h22 : ¬ p false 0 6 := fun t => c18975 h t h17 h3 h8 _x1
  have h23 : ¬ p false 2 6 := fun t => c294 h h15 _x1 h0 h17 t h3
  have h24 : ¬ p false 3 4 := fun t => c18939 h h3 t h10 h19 _x1
  have h25 : ¬ p false 1 4 := fun t => c56 h h1 _x1 t h19 h8 h3
  have h26 : ¬ p false 2 4 := fun t => c66 h h15 _x1 h0 h19 t h3
  exact c1836 h h18 h25 h26 h24 h22 h21 h23 h20
theorem c20099 (_x19 : p false 4 5) (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p true 2 6 := fun t => c20098 h t _x23 _x1 _x27 _x34 _x39 _x37
  have h2 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h1)
  have h3 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h4 : ¬ p true 2 3 := fun t => c20090 h t _x27 _x34 _x39 _x37
  have h5 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h6 : ¬ p false 2 5 := fun t => c20088 h t _x27 _x34 _x39 _x37
  have h7 : p true 2 5 := Classical.byContradiction (fun t => c14 h h6 t)
  have h8 : ¬ p true 3 5 := fun t => c711 h _x27 h5 _x34 h7 t _x39
  have h9 : ¬ p true 0 5 := fun t => c733 h _x27 t h7 _x34 _x37 _x39
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : ¬ p false 1 3 := fun t => c20093 h _x19 t _x23 _x1 _x27 _x34 _x39 _x37
  have h12 : ¬ p false 4 6 := fun t => c412 h h3 _x1 h0 _x19 t h2
  have h13 : p true 1 3 := Classical.byContradiction (fun t => c8 h h11 t)
  have h14 : p true 4 6 := Classical.byContradiction (fun t => c20 h h12 t)
  have h15 : ¬ p true 5 6 := fun t => c825 h h10 h13 _x39 t h7 _x34
  exact c19935 h h4 h14 h9 h1 h8 h15 _x1 _x27 _x34 h10 _x39
theorem c20100 (_x23 : ¬ p true 0 2) (_x1 : p false 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : ¬ p true 2 3 := fun t => c20090 h t _x27 _x34 _x39 _x37
  have h2 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h1)
  have h3 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h4 : ¬ p false 2 5 := fun t => c20088 h t _x27 _x34 _x39 _x37
  have h5 : p true 2 5 := Classical.byContradiction (fun t => c14 h h4 t)
  have h6 : ¬ p true 3 5 := fun t => c711 h _x27 h3 _x34 h5 t _x39
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h6)
  have h8 : ¬ p true 0 5 := fun t => c733 h _x27 t h5 _x34 _x37 _x39
  have h9 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h8)
  have h10 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h11 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h12 : ¬ p true 2 6 := fun t => c20098 h t _x23 _x1 _x27 _x34 _x39 _x37
  have h13 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h12)
  have h14 : ¬ p false 1 6 := fun t => c298 h h9 _x1 t h13 h2 h7
  have h15 : p true 1 6 := Classical.byContradiction (fun t => c11 h h14 t)
  have h16 : ¬ p false 4 5 := fun t => c20099 h t _x23 _x1 _x27 _x34 _x39 _x37
  have h17 : p true 4 5 := Classical.byContradiction (fun t => c19 h h16 t)
  have h18 : ¬ p true 1 2 := fun t => c485 h _x27 h3 h17 h5 t h15
  have h19 : p true 5 6 := Classical.byContradiction (fun t => c1555 h _x23 h18 h1 h12 h8 h0 h6 t)
  have h20 : ¬ p true 1 3 := fun t => c825 h h10 t _x39 h19 h5 _x34
  have h21 : ¬ p true 0 3 := fun t => c705 h h3 t _x39 h19 h5 _x34
  have h22 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h20)
  have h23 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h21)
  have h24 : ¬ p false 0 4 := fun t => c18026 h t h23 h11 h22
  exact c20028 h h13 h23 h9 h11 h7 h2 h22 h24 h16
theorem c20101 (_x22 : ¬ p true 0 1) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 2 3 := fun t => c20090 h t _x27 _x34 _x39 _x37
  have h1 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h0)
  have h2 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h3 : ¬ p false 2 5 := fun t => c20088 h t _x27 _x34 _x39 _x37
  have h4 : p true 2 5 := Classical.byContradiction (fun t => c14 h h3 t)
  have h5 : ¬ p true 3 5 := fun t => c711 h _x27 h2 _x34 h4 t _x39
  have h6 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h7 : ¬ p true 0 5 := fun t => c733 h _x27 t h4 _x34 _x37 _x39
  have h8 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h7)
  have h9 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h10 : p false 0 1 := Classical.byContradiction (fun t => c1 h t _x22)
  have h11 : p true 0 2 := Classical.byContradiction (fun t => c20100 h t h10 _x27 _x34 _x39 _x37)
  have h12 : ¬ p true 1 3 := fun t => c211 h _x27 h11 _x34 h9 t _x39
  have h13 : ¬ p true 1 2 := fun t => c195 h _x27 h11 t h9 _x37 _x39
  have h14 : ¬ p true 5 6 := fun t => c655 h h2 h11 h4 t _x39 _x37
  have h15 : ¬ p true 4 5 := fun t => c651 h _x27 h11 h4 t _x37 _x39
  have h16 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h12)
  have h17 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h14)
  have h18 : p true 1 6 := Classical.byContradiction (fun t => c20053 h h15 h12 h7 h14 t h13 _x22 h2 _x27 _x34 _x39)
  have h19 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h15)
  have h20 : ¬ p false 2 4 := fun t => c34 h h8 h10 h16 h1 t h19
  have h21 : ¬ p false 3 6 := fun t => c18897 h t h17 h10 h1 h8
  have h22 : ¬ p false 0 6 := fun t => c18975 h t h17 h1 h6 h10
  have h23 : ¬ p false 2 6 := fun t => c276 h h8 h10 h16 h1 t h17
  have h24 : ¬ p true 0 3 := fun t => c213 h t h11 _x34 h9 h18 _x39
  have h25 : ¬ p false 1 6 := fun t => c19943 h t h18 h1 h8 h6 h17 h10 _x34 h9 _x39
  have h26 : ¬ p false 3 4 := fun t => c18939 h h1 t h8 h19 h10
  have h27 : ¬ p false 0 4 := fun t => c18899 h h1 t h10 h6 h19
  have h28 : p false 1 4 := Classical.byContradiction (fun t => c1836 h h27 t h20 h26 h22 h25 h23 h21)
  have h29 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h24)
  exact c18919 h h28 h1 h29 h8 h19
theorem c20102 (_x23 : p true 0 2) (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p false 2 5 := fun t => c20088 h t _x27 _x34 _x39 _x37
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : p true 0 1 := Classical.byContradiction (fun t => c20101 h t _x27 _x34 _x39 _x37)
  have h5 : ¬ p true 5 6 := fun t => c395 h _x27 h4 h1 _x34 h3 t
  have h6 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h5)
  have h7 : ¬ p true 2 3 := fun t => c20090 h t _x27 _x34 _x39 _x37
  have h8 : ¬ p true 1 3 := fun t => c20084 h h4 h7 t _x27 _x34 _x39 _x37
  have h9 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h8)
  have h10 : ¬ p true 1 2 := fun t => c147 h _x27 h4 t _x34 _x37 _x39
  have h11 : p false 2 3 := Classical.byContradiction (fun t => c12 h t h7)
  have h12 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h13 : ¬ p true 3 5 := fun t => c711 h _x27 h12 _x34 h3 t _x39
  have h14 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h13)
  have h15 : ¬ p true 0 5 := fun t => c733 h _x27 t h3 _x34 _x37 _x39
  have h16 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h15)
  have h17 : ¬ p true 4 5 := fun t => c651 h _x27 _x23 h3 t _x37 _x39
  have h18 : ¬ p true 1 6 := fun t => c185 h _x23 h4 t _x39 _x37 _x34
  have h19 : ¬ p true 2 6 := fun t => c173 h _x23 h4 h1 _x37 _x39 t
  have h20 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h17)
  have h21 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h22 : p false 2 6 := Classical.byContradiction (fun t => c15 h t h19)
  have h23 : ¬ p false 0 1 := fun t => c19930 h h19 h5 h15 h13 h10 h7 h4 t _x34 _x39 _x37
  have h24 : ¬ p false 3 4 := fun t => c860 h h21 h0 h20 t h11 h22
  have h25 : ¬ p false 1 4 := fun t => c844 h h21 t h20 h14 h11 h22
  have h26 : ¬ p false 2 4 := fun t => c814 h h21 h9 h14 h20 t h22
  have h27 : ¬ p false 0 3 := fun t => c18920 h h6 t h21 h11 h16
  have h28 : ¬ p false 0 2 := fun t => c324 h h16 t h11 h9 h21 h6
  exact c15248 h h11 h24 h25 h20 h0 h26 h23 h28 h22 h27 h9
theorem c20103 (_x27 : p true 0 6) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c19964 h t _x27 _x34 _x39 _x37)
  have h2 : ¬ p false 2 5 := fun t => c20088 h t _x27 _x34 _x39 _x37
  have h3 : p true 2 5 := Classical.byContradiction (fun t => c14 h h2 t)
  have h4 : ¬ p true 0 5 := fun t => c733 h _x27 t h3 _x34 _x37 _x39
  have h5 : ¬ p true 3 5 := fun t => c711 h _x27 h1 _x34 h3 t _x39
  have h6 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h4)
  have h7 : p false 3 5 := Classical.byContradiction (fun t => c17 h t h5)
  have h8 : ¬ p true 2 3 := fun t => c20090 h t _x27 _x34 _x39 _x37
  have h9 : p true 0 1 := Classical.byContradiction (fun t => c20101 h t _x27 _x34 _x39 _x37)
  have h10 : ¬ p true 1 2 := fun t => c147 h _x27 h9 t _x34 _x37 _x39
  have h11 : ¬ p true 1 3 := fun t => c20084 h h9 h8 t _x27 _x34 _x39 _x37
  have h12 : ¬ p true 5 6 := fun t => c395 h _x27 h9 h0 _x34 h3 t
  have h13 : p false 1 3 := Classical.byContradiction (fun t => c8 h t h11)
  have h14 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h15 : ¬ p true 0 2 := fun t => c20102 h t _x27 _x34 _x39 _x37
  have h16 : p false 0 2 := Classical.byContradiction (fun t => c2 h t h15)
  have h17 : ¬ p false 0 1 := fun t => c20100 h h15 t _x27 _x34 _x39 _x37
  have h18 : ¬ p true 0 3 := fun t => c20034 h h5 h9 h8 h10 t h4 h15 _x34 h0 _x39
  have h19 : ¬ p false 0 6 := fun t => c18976 h h14 t h7 h16 h13
  have h20 : p false 0 3 := Classical.byContradiction (fun t => c3 h t h18)
  have h21 : p false 2 6 := Classical.byContradiction (fun t => c17286 h h2 t h19 h13 h17)
  exact c18940 h h20 h14 h21 h13 h6
theorem c20104 (_x21 : p false 5 6) (_x35 : p true 2 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x6 : p false 0 6) (_x34 : p true 2 4) (_x30 : p true 1 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 3 5 := fun t => c18976 h _x21 _x6 t _x2 _x8
  have h2 : ¬ p false 0 3 := fun t => c344 h t _x2 _x15 _x21 h0 _x8
  have h3 : p true 3 5 := Classical.byContradiction (fun t => c17 h h1 t)
  have h4 : p true 0 3 := Classical.byContradiction (fun t => c3 h h2 t)
  exact c49 h h4 _x22 _x30 _x34 _x35 h3
theorem c20105 (_x35 : p true 2 5) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x25 : p true 0 4) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : ¬ p true 1 5 := fun t => c19482 h t
  have h1 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h2 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h3 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h2)
  have h4 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h5 : ¬ p false 5 6 := fun t => c20104 h t _x35 _x8 _x15 h1 _x22 h3 _x34 h4
  have h6 : p true 5 6 := Classical.byContradiction (fun t => c21 h h5 t)
  have h7 : ¬ p true 0 5 := fun t => c517 h t _x22 h4 _x37 _x39 h6
  have h8 : ¬ p true 1 3 := fun t => c825 h h4 t _x39 h6 _x35 _x34
  have h9 : ¬ p true 1 6 := fun t => c427 h _x25 _x22 t h6 _x35 _x34
  have h10 : ¬ p true 0 3 := fun t => c705 h _x25 t _x39 h6 _x35 _x34
  have h11 : ¬ p true 1 2 := fun t => c775 h h4 t _x35 h6 _x39 _x37
  exact c899 h _x23 h10 h7 h2 h11 h8 h0 h9
theorem c20106 (_x42 : p true 5 6) (_x24 : p true 0 3) (_x8 : p false 1 3) (_x15 : p false 2 6) (_x2 : p false 0 2) (_x22 : p true 0 1) (_x6 : p false 0 6) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h2 : ¬ p true 0 5 := fun t => c517 h t _x22 h1 _x37 _x39 _x42
  have h3 : ¬ p true 4 5 := fun t => c521 h _x24 _x22 h1 t _x42 _x39
  have h4 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h2)
  have h5 : p false 4 5 := Classical.byContradiction (fun t => c19 h t h3)
  have h6 : ¬ p false 3 5 := fun t => c18911 h _x6 _x15 _x8 h4 t
  have h7 : ¬ p false 4 6 := fun t => c18893 h h0 t h5 _x6 _x2
  have h8 : p true 3 5 := Classical.byContradiction (fun t => c17 h h6 t)
  have h9 : p true 4 6 := Classical.byContradiction (fun t => c20 h h7 t)
  exact c525 h _x24 _x22 h1 h9 _x42 h8
theorem c20107 (_x19 : p false 4 5) (_x5 : p false 0 5) (_x11 : p false 1 6) (_x12 : ¬ p false 2 3) (_x3 : ¬ p false 0 3) (_x14 : p false 2 5) (_x8 : p false 1 3) (_x2 : p false 0 2) (_x6 : p false 0 6) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : ¬ p false 4 6 := fun t => c18893 h h0 t _x19 _x6 _x2
  have h2 : ¬ p false 2 4 := fun t => c18930 h _x6 t _x11 _x19 _x5
  exact c18496 h _x6 _x12 _x14 _x5 _x8 _x3 _x11 h1 h2 _x2 _x19
theorem c20108 (_x8 : p false 1 3) (_x15 : p false 2 6) (_x1 : ¬ p false 0 1) (_x23 : ¬ p true 0 2) (_x22 : p true 0 1) (_x34 : p true 2 4) (_x39 : p true 3 6) (_x37 : p true 3 4) : False := by
  have h0 : p false 1 5 := Classical.byContradiction (fun t => c19483 h t)
  have h1 : p true 0 4 := Classical.byContradiction (fun t => c16879 h t _x1)
  have h2 : p false 0 2 := Classical.byContradiction (fun t => c2 h t _x23)
  have h3 : ¬ p true 0 6 := fun t => c20103 h t _x34 _x39 _x37
  have h4 : p false 0 6 := Classical.byContradiction (fun t => c6 h t h3)
  have h5 : p true 1 4 := Classical.byContradiction (fun t => c19928 h t _x39 _x37)
  have h6 : ¬ p false 0 4 := fun t => c17144 h t _x8 _x1
  have h7 : ¬ p true 2 5 := fun t => c20105 h t _x8 _x15 h1 _x23 _x22 _x34 _x39 _x37
  have h8 : p false 2 5 := Classical.byContradiction (fun t => c14 h t h7)
  have h9 : ¬ p false 3 6 := fun t => c330 h h4 h2 h8 h0 _x8 t
  have h10 : ¬ p false 0 3 := fun t => c350 h h4 t _x8 h0 h8 _x15
  have h11 : p true 0 3 := Classical.byContradiction (fun t => c3 h h10 t)
  have h12 : ¬ p true 5 6 := fun t => c20106 h t h11 _x8 _x15 h2 _x22 h4 _x39 _x37
  have h13 : p false 5 6 := Classical.byContradiction (fun t => c21 h t h12)
  have h14 : ¬ p false 2 3 := fun t => c322 h h4 h2 t _x8 h0 h13
  have h15 : ¬ p false 3 5 := fun t => c18976 h h13 h4 t h2 _x8
  have h16 : p true 2 3 := Classical.byContradiction (fun t => c12 h h14 t)
  have h17 : p true 3 5 := Classical.byContradiction (fun t => c17 h h15 t)
  have h18 : ¬ p true 1 6 := fun t => c183 h h1 _x22 t _x39 h16 _x34
  have h19 : ¬ p true 0 5 := fun t => c47 h t _x22 h5 _x34 h16 h17
  have h20 : p false 1 6 := Classical.byContradiction (fun t => c11 h t h18)
  have h21 : p false 0 5 := Classical.byContradiction (fun t => c5 h t h19)
  have h22 : ¬ p false 4 5 := fun t => c20107 h t h21 h20 h14 h10 h8 _x8 h2 h4
  have h23 : ¬ p false 1 4 := fun t => c17999 h h13 t h15 h21 h9 h6 h10 h20 h2 _x8 h22
  have h24 : p false 2 4 := Classical.byContradiction (fun t => c1621 h h10 h14 h15 h9 h6 h23 t h22)
  have h25 : p false 4 6 := Classical.byContradiction (fun t => c1619 h h10 h14 h15 h9 h6 h23 h22 t)
  exact c18928 h h0 h25 h4 h24 h21
end A5.SevenCert
